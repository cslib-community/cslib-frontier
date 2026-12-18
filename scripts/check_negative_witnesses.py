#!/usr/bin/env python3
"""Ratchet check ensuring newly added cryptographic security games carry a checked negative witness.

Usage: python3 scripts/check_negative_witnesses.py [--base REF | --all | --report]
           [--json [FILE]] [--root DIR]

A security game or experiment whose winning condition is accidentally unsatisfiable (or whose
security predicate holds vacuously for every candidate scheme) compiles cleanly and makes every
positive security theorem trivial. This check scans newly added public security game / experiment
definitions (`*Game`, `*Experiment`, `SecurityGame`, or public defs/abbrevs returning `Game` /
`Experiment`) under `CslibFrontier/Crypto/**/*.lean` (outside `Internal` namespaces/paths and the
abstract `CslibFrontier/Crypto/Game.lean` / `CslibFrontier/Crypto/Game/` combinators) and verifies
that each has a checked (no `sorry`/`admit`/`native_decide`) negative witness via one of:

1. Direct checked attack: a `theorem`, `lemma`, or `example` (including inline `private example`)
   in the defining module, a sibling module in the same subsystem, a file changed in the PR, or
   `CslibFrontierTests/Crypto/` whose signature references the game and establishes a nontrivial
   attack outcome (`= 1`, `> 0`, `0 <`, `≠ 0`, `= PMF.pure true`, an explicit positive lower bound
   on `advantage`/`succProbability`/`Pr[...]`, or `¬ Negligible` / `¬ Indistinguishable`).
2. Linked security-predicate refutation: a checked `theorem`, `lemma`, or `example` proving
   `¬ <Pred> ...` or an explicit positive advantage bound for a security predicate / advantage
   wrapper in the same subsystem whose body references the game.
3. Verified annotation: a real Lean line comment immediately preceding the game (or on its
   signature lines):
       -- negative-witness: <path.lean> <decl_name>
       -- negative-witness: <decl_name>
   whose target declaration is verified to exist without `sorry`/`admit`/`native_decide`, or an
   explicit documented exemption:
       -- negative-witness: exempt (<non-empty reason>)
       -- negative-witness: exempt-file (<non-empty reason>)

In `--base REF` mode (default `origin/main`), only newly added game/experiment definitions in
added, modified, renamed, copied, or untracked `.lean` files under `CslibFrontier/Crypto/` are
enforced; pre-existing games on `REF` are grandfathered. `--report` audits the entire
`CslibFrontier/Crypto/` tree and exits 0.

Pure Python 3 standard library; sources only (no Lean build outputs required).
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter, defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

import check_encoding_readability as cer  # noqa: E402
from check_game_spelling import extract_line_comments  # noqa: E402
from proof_lengths import signature_end  # noqa: E402

CRYPTO_DIR = "CslibFrontier/Crypto"
CRYPTO_TESTS_DIR = "CslibFrontierTests/Crypto"

_FRAMEWORK_EXCLUDED_FILES = frozenset({
    "CslibFrontier/Crypto/Game.lean",
})
_FRAMEWORK_EXCLUDED_PREFIXES = (
    "CslibFrontier/Crypto/Game/",
)

_NON_GAME_ROLE_SUFFIXES = (
    "Distinguisher",
    "Adversary",
    "Forger",
    "Breaker",
    "Attacker",
    "Reduction",
    "Simulator",
    "Extractor",
    "Oracle",
    "Challenger",
    "Handler",
    "Sampler",
    "KeyGen",
    "Scheme",
    "Protocol",
    "Encoder",
    "Decoder",
    "Inverter",
    "Solver",
    "Prover",
    "Verifier",
)
_GAME_TYPE_RE = re.compile(
    r"(?<![\w'.!?])(?:(?:Cslib\.Crypto|Crypto)\.)?(?:Game|Experiment|SecurityGame)(?![\w'!?])"
)
_NON_GAME_RETURN_RE = re.compile(
    r"^\s*(?:Type\b|Sort\b|Prop\b|ℕ\b|Nat\b|ℤ\b|Int\b|ℝ≥0∞|ℝ≥0|ℝ\b|Real\b|"
    r"NNReal\b|ENNReal\b|Bool\b|String\b|List\s+Bool\b|Fin\b|Unit\b|PUnit\b)"
)
_IDENT_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
_SORRY_OR_NATIVE_RE = re.compile(r"(?<![\w'.!?])(?:sorry|admit|native_decide)(?![\w'!?])")

_IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z_][A-Za-z0-9_.]*)",
    re.M,
)

# Conclusion patterns indicating a genuine negative witness / nontrivial attack outcome
# (evaluated strictly on the theorem's conclusion after binders and `→` hypotheses, never on
# hypotheses like `(hn : 0 < n)`, lambda arrows `=> 0`, or reduction upper bounds).
_ATTACK_NEGATION_RE = re.compile(r"¬|(?<![\w'.!?])Not(?![\w'!?])|→\s*False(?![\w'!?])")
_ATTACK_EQ_ONE_RE = re.compile(
    r"(?<![!<>=:])=\s*(?:\(\s*1\s*(?::[^)]+)?\)|1)(?!\s*[0-9/]|(?:\s*\*\s*0))(?![\w'!?])"
)
_ATTACK_PURE_TRUE_RE = re.compile(r"(?<![!<>=:])=\s*(?:Probability\.)?PMF\.pure\s+true(?![\w'!?])")
_ATTACK_POS_GT_RE = re.compile(r"(?<![=<≥-])>\s*0(?![\w'.])|(?<![\w'.])0\s*<(?![=])")
_ATTACK_NE_ZERO_RE = re.compile(r"≠\s*0(?![\w'.])|(?<![\w'.])0\s*≠")
_ATTACK_NUMERIC_LOWER_BOUND_RE = re.compile(
    r"(?:(?:\(\s*1\s*(?::[^)]+)?\)\s*/\s*\S+|1\s*/\s*[1-9]\S*|2⁻¹|\([^)\n]+\)⁻¹|"
    r"(?<![\w'.])1(?![\w'.]))\s*(?:≤|<)\s*"
    r"(?:(?:\(\s*)?(?:(?:Game|Experiment)\.(?:advantage|succProbability)|"
    r"Pr\[|distAdvantage|[A-Za-z_][A-Za-z0-9_.]*[Aa]dvantage(?![\w'!?]))))"
)
_ATTACK_POS_FRAC_EQ_RE = re.compile(
    r"(?<![!<>=:])=\s*(?:\(\s*1\s*(?::[^)]+)?\)\s*/|1\s*/\s*[1-9]|2⁻¹|\([^)\n]+\)⁻¹)"
)
_SECURITY_PRED_HINT_RE = re.compile(
    r"(?<![\w'.!?])(?:Prop|Game\.Indistinguishable|Game\.IndistinguishableWithin|"
    r"Negligible|Game\.advantage|Experiment\.advantage|Game\.succProbability|"
    r"Experiment\.succProbability)(?![\w'!?])"
)

_ANNOT_EXEMPT_FILE_RE = re.compile(
    r"--\s*negative-witness:\s*exempt-file\s*\((?P<reason>[^)\n]+)\)"
)
_ANNOT_EXEMPT_DECL_RE = re.compile(
    r"--\s*negative-witness:\s*exempt\s*\((?P<reason>[^)\n]+)\)"
)
_ANNOT_REF_RE = re.compile(r"--\s*negative-witness:\s*(?P<target>.+)$")
_MD_LINK_RE = re.compile(r"\[[^\]]*\]\(([^)\s]+)\)")
_BACKTICK_RE = re.compile(r"`([^`\n]+)`")


@dataclass(frozen=True)
class GameDef:
    """A public security game or experiment definition under `CslibFrontier/Crypto/`."""

    file: str
    line: int
    keyword: str
    full_name: str
    short_name: str
    signature: str
    annotation_kind: str = ""  # "", "exempt", "ref"
    annotation_value: str = ""


@dataclass(frozen=True)
class WitnessDecl:
    """A checked (sorry-free) theorem/lemma/example witnessing a nontrivial attack or refutation."""

    file: str
    line: int
    keyword: str
    full_name: str
    short_name: str
    private: bool
    has_negation: bool
    has_attack_bound: bool
    sig_idents: frozenset[str]
    all_idents: frozenset[str]

    @property
    def label(self) -> str:
        name = self.full_name or f"{self.keyword}@{self.line}"
        return f"{self.file}:{self.line} ({name})"


@dataclass(frozen=True)
class GameAudit:
    """Audit outcome for one canonical security game definition."""

    game: GameDef
    status: str  # "witnessed", "exempt", "missing", "invalid_ref"
    witness_kind: str = ""  # "direct", "via_predicate", "inline_example", "annotated", "exempt", ""
    witness_ref: str = ""
    message: str = ""


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args], cwd=root, capture_output=True, text=True, encoding="utf-8"
    )


def comparison_base(root: Path, ref: str) -> str:
    """Return the merge base of `ref` and `HEAD`, or `ref` itself when there is none."""
    resolved = _git(root, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    if resolved.returncode:
        sys.exit(f"cannot resolve the comparison base {ref}: {resolved.stderr.strip()}")
    commit = resolved.stdout.strip()
    base = _git(root, "merge-base", commit, "HEAD")
    if base.returncode == 0 and base.stdout.strip():
        return base.stdout.strip()
    return commit


def changed_crypto_files(root: Path, cmp_base: str) -> tuple[list[tuple[str, str | None]], set[str]]:
    """Return `(changed_crypto_pairs, all_changed_lean_files)` since `cmp_base`."""
    diff = _git(root, "diff", "--no-ext-diff", "-M", "--name-status", "-z", cmp_base, "--")
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    tokens = diff.stdout.split("\0")
    crypto_entries: dict[str, str | None] = {}
    all_changed: set[str] = set()
    i = 0
    while i < len(tokens) and tokens[i]:
        status = tokens[i]
        if status.startswith(("R", "C")):
            old_path, new_path = tokens[i + 1], tokens[i + 2]
            i += 3
            if new_path.endswith(".lean"):
                all_changed.add(new_path)
                if new_path.startswith(CRYPTO_DIR + "/"):
                    is_in_crypto_rename = (
                        status.startswith("R") and old_path.startswith(CRYPTO_DIR + "/")
                    )
                    crypto_entries[new_path] = old_path if is_in_crypto_rename else None
        else:
            path = tokens[i + 1]
            i += 2
            if status == "D" or not path.endswith(".lean"):
                continue
            all_changed.add(path)
            if path.startswith(CRYPTO_DIR + "/"):
                crypto_entries[path] = None if status == "A" else path

    untracked = _git(root, "ls-files", "--others", "--exclude-standard", "-z")
    if untracked.returncode:
        sys.exit(f"git ls-files failed: {untracked.stderr.strip()}")
    for path in untracked.stdout.split("\0"):
        if path.endswith(".lean"):
            all_changed.add(path)
            if path.startswith(CRYPTO_DIR + "/"):
                crypto_entries.setdefault(path, None)
    return sorted(crypto_entries.items()), all_changed


def _qualify(namespace: tuple[str, ...], raw_name: str) -> str:
    if raw_name.startswith("_root_."):
        return raw_name[len("_root_."):]
    return ".".join((*namespace, raw_name)) if namespace else raw_name


def _is_excluded_crypto_file(rel_path: str) -> bool:
    if "Internal" in Path(rel_path).parts:
        return True
    return (
        rel_path in _FRAMEWORK_EXCLUDED_FILES
        or rel_path.startswith(_FRAMEWORK_EXCLUDED_PREFIXES)
    )


def _return_type_of_signature(signature: str) -> str:
    """Return the text after the top-level `:` introducing a declaration's return type, or ''."""
    depth = 0
    i = 0
    n = len(signature)
    while i < n:
        ch = signature[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            prev_ch = signature[i - 1] if i > 0 else ""
            next_ch = signature[i + 1] if i + 1 < n else ""
            if prev_ch != ":" and next_ch not in (":", "="):
                return signature[i + 1:].strip()
        i += 1
    return ""


def _is_game_definition(short_name: str, signature: str) -> bool:
    """Whether a public `def`/`abbrev` represents a canonical security game or experiment."""
    if short_name.endswith(_NON_GAME_ROLE_SUFFIXES):
        return False
    ret = _return_type_of_signature(signature)
    if ret and _NON_GAME_RETURN_RE.match(ret):
        return False
    name_matches = (
        short_name in ("game", "experiment", "Game", "Experiment", "SecurityGame")
        or short_name.endswith(("Game", "Experiment"))
    )
    if name_matches:
        return True
    if ret and _GAME_TYPE_RE.search(ret):
        return True
    return False


def _extract_idents(masked_text: str) -> frozenset[str]:
    """Return all identifier tokens (plus their final dot components) in masked Lean source."""
    found: set[str] = set()
    for tok in _IDENT_TOKEN_RE.findall(masked_text):
        found.add(tok)
        if "." in tok:
            found.add(tok.rsplit(".", 1)[-1])
    return frozenset(found)


def _decl_annotation(
    comments: dict[int, str],
    file_exempt: str,
    prev_code_end_line: int,
    sig_end_line: int,
) -> tuple[str, str]:
    """Return `(kind, value)` from `-- negative-witness:` comments on a game declaration."""
    for line_no in range(prev_code_end_line + 1, sig_end_line + 1):
        comment = comments.get(line_no)
        if not comment:
            continue
        m_ex = _ANNOT_EXEMPT_DECL_RE.search(comment)
        if m_ex and m_ex.group("reason").strip():
            return "exempt", m_ex.group("reason").strip()
        m_ref = _ANNOT_REF_RE.search(comment)
        if m_ref:
            target = m_ref.group("target").strip()
            if target and not target.startswith(("exempt", "exempt-file")):
                return "ref", target
    if file_exempt:
        return "exempt", file_exempt
    return "", ""


@dataclass
class ParsedModule:
    """Extracted games, linked predicates, witnesses, imports, and checked decl names for one file."""

    file: str
    imports: frozenset[str]
    games: list[GameDef]
    # Maps short/full predicate or advantage def name -> set of identifiers mentioned in its body.
    pred_bodies: dict[str, tuple[str, frozenset[str]]]
    witnesses: list[WitnessDecl]
    checked_decl_names: set[str]  # full and short names of sorry-free declarations


def _proposition_conclusion(signature: str) -> str:
    """Extract the final conclusion of a theorem/lemma/example signature, skipping binder groups
    and top-level `→` hypotheses (e.g., `(hn : 0 < n)` does not count as an attack bound)."""
    prop = _return_type_of_signature(signature)
    if not prop:
        return signature.strip()
    # Walk to the segment after the last top-level `→` that does NOT lead directly to `False`
    # (preserve `P → False` as a negation conclusion).
    depth = 0
    last_arrow_end = 0
    i = 0
    n = len(prop)
    while i < n:
        ch = prop[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == "→":
            tail = prop[i + 1:].strip()
            if not re.match(r"^False(?![\w'!?])", tail):
                last_arrow_end = i + 1
        i += 1
    return prop[last_arrow_end:].strip()


def _has_attack_bound(conclusion: str) -> bool:
    return bool(
        _ATTACK_EQ_ONE_RE.search(conclusion)
        or _ATTACK_PURE_TRUE_RE.search(conclusion)
        or _ATTACK_POS_GT_RE.search(conclusion)
        or _ATTACK_NE_ZERO_RE.search(conclusion)
        or _ATTACK_NUMERIC_LOWER_BOUND_RE.search(conclusion)
        or _ATTACK_POS_FRAC_EQ_RE.search(conclusion)
    )


def parse_module(rel_path: str, text: str, *, extract_games: bool = True) -> ParsedModule:
    """Parse one Lean file into security game definitions, predicates, and checked witnesses."""
    cmds = list(cer.commands(text))
    if not cmds:
        return ParsedModule(rel_path, frozenset(), [], {}, [], set())

    syntax = cmds[0].syntax
    imports = frozenset(_IMPORT_LINE_RE.findall(syntax))
    has_annot = "negative-witness:" in text
    comments = extract_line_comments(text) if has_annot else {}
    newlines = [m.start() for m in re.finditer("\n", syntax)] if has_annot else []

    def line_of(offset: int) -> int:
        return bisect.bisect_left(newlines, offset) + 1

    file_exempt = ""
    if comments:
        first_decl_line = next(
            (c.line for c in cmds if c.keyword in cer.DECLARATIONS),
            max(comments) + 1,
        )
        for line_no in sorted(comments):
            if line_no >= first_decl_line:
                break
            m = _ANNOT_EXEMPT_FILE_RE.search(comments[line_no])
            if m and m.group("reason").strip():
                file_exempt = m.group("reason").strip()

    games: list[GameDef] = []
    pred_bodies: dict[str, tuple[str, frozenset[str]]] = {}
    witnesses: list[WitnessDecl] = []
    checked_decl_names: set[str] = set()
    excluded_for_games = not extract_games or _is_excluded_crypto_file(rel_path)

    for cmd in cmds:
        kw = cmd.keyword
        if kw not in cer.DECLARATIONS and kw != "example":
            continue

        if kw == "example":
            after_kw = cmd.text[cmd.pos:]
            try:
                sig_end_off, body_start = signature_end(after_kw)
                sig = after_kw[:sig_end_off]
                body = after_kw[body_start:]
            except ValueError:
                sig = after_kw
                body = ""
            if _SORRY_OR_NATIVE_RE.search(body):
                continue
            concl = _proposition_conclusion(sig)
            has_neg = bool(_ATTACK_NEGATION_RE.search(concl))
            has_atk = _has_attack_bound(concl)
            if has_neg or has_atk:
                sig_idents = _extract_idents(sig)
                all_idents = sig_idents | _extract_idents(body)
                witnesses.append(
                    WitnessDecl(
                        file=rel_path,
                        line=cmd.line,
                        keyword="example",
                        full_name="",
                        short_name="",
                        private="private" in cmd.modifiers or not cmd.public,
                        has_negation=has_neg,
                        has_attack_bound=has_atk,
                        sig_idents=sig_idents,
                        all_idents=all_idents,
                    )
                )
            continue

        raw_name, pos, split = cmd.parts()
        if not raw_name:
            continue
        full_name = _qualify(cmd.scope.namespace, raw_name)
        short_name = full_name.rsplit(".", 1)[-1]
        signature = cmd.text[pos:split]
        body = cmd.text[split:]

        is_sorry_free = not bool(_SORRY_OR_NATIVE_RE.search(body))
        if is_sorry_free:
            checked_decl_names.add(full_name)
            checked_decl_names.add(short_name)

        if kw in ("def", "abbrev"):
            is_internal = "Internal" in cmd.scope.namespace or "Internal" in raw_name.split(".")
            is_game = (
                not excluded_for_games
                and not is_internal
                and cmd.public
                and _is_game_definition(short_name, signature)
            )
            if is_game:
                annot_kind, annot_val = "", ""
                if comments or file_exempt:
                    k = cmd.start - 1
                    while k >= 0 and syntax[k].isspace():
                        k -= 1
                    prev_line = line_of(k) if k >= 0 else 0
                    sig_end_line = line_of(cmd.start + split)
                    annot_kind, annot_val = _decl_annotation(
                        comments, file_exempt, prev_line, sig_end_line
                    )
                games.append(
                    GameDef(
                        file=rel_path,
                        line=cmd.line,
                        keyword=kw,
                        full_name=full_name,
                        short_name=short_name,
                        signature=signature,
                        annotation_kind=annot_kind,
                        annotation_value=annot_val,
                    )
                )
            elif (
                not is_internal
                and ("private" not in cmd.modifiers)
                and (
                    short_name.endswith("Advantage")
                    or short_name == "advantage"
                    or _SECURITY_PRED_HINT_RE.search(signature)
                    or _SECURITY_PRED_HINT_RE.search(body)
                )
            ):
                pred_bodies[full_name] = (short_name, _extract_idents(body))
        elif kw in ("theorem", "lemma") and is_sorry_free:
            concl = _proposition_conclusion(signature)
            has_neg = bool(_ATTACK_NEGATION_RE.search(concl))
            has_atk = _has_attack_bound(concl)
            if has_neg or has_atk:
                sig_idents = _extract_idents(signature)
                all_idents = sig_idents | _extract_idents(body)
                witnesses.append(
                    WitnessDecl(
                        file=rel_path,
                        line=cmd.line,
                        keyword=kw,
                        full_name=full_name,
                        short_name=short_name,
                        private="private" in cmd.modifiers,
                        has_negation=has_neg,
                        has_attack_bound=has_atk,
                        sig_idents=sig_idents,
                        all_idents=all_idents,
                    )
                )

    return ParsedModule(rel_path, imports, games, pred_bodies, witnesses, checked_decl_names)


def _sibling_files(root: Path, rel_path: str) -> list[str]:
    """Return repository-relative `.lean` sibling files in the same Crypto subsystem."""
    resolved_root = root.resolve()
    p = resolved_root / rel_path
    parent = p.parent
    siblings: set[str] = set()
    if parent.is_dir() and parent != resolved_root / CRYPTO_DIR:
        for cand in parent.glob("*.lean"):
            if cand.is_file() and not cand.is_symlink():
                siblings.add(cand.relative_to(resolved_root).as_posix())
        # Also include parent-level companion file (e.g. `Foo.lean` alongside `Foo/Security.lean`).
        companion = parent.with_suffix(".lean")
        if companion.is_file() and not companion.is_symlink():
            siblings.add(companion.relative_to(resolved_root).as_posix())
    # Also include child subdirectory matching stem (e.g. `Foo/*.lean` alongside `Foo.lean`).
    subdir = p.with_suffix("")
    if subdir.is_dir():
        for cand in subdir.glob("*.lean"):
            if cand.is_file() and not cand.is_symlink():
                siblings.add(cand.relative_to(resolved_root).as_posix())
    return sorted(siblings)


def _parse_annotation_target(root: Path, game_file: str, raw: str) -> tuple[str | None, str | None]:
    """Parse `-- negative-witness: [file.lean] decl_name` into `(rel_file_or_None, decl_name)`."""
    resolved_root = root.resolve()
    game_dir = (resolved_root / game_file).parent
    rel_file: str | None = None
    decl_name: str | None = None

    m_link = _MD_LINK_RE.search(raw)
    if m_link:
        target = m_link.group(1).split("#", 1)[0]
        cand = (game_dir / target) if target.startswith(("./", "../")) else (resolved_root / target)
        try:
            rel_file = cand.resolve().relative_to(resolved_root).as_posix()
        except ValueError:
            rel_file = target
        rest = raw[:m_link.start()] + " " + raw[m_link.end():]
    else:
        rest = raw

    backticked = [t.strip() for t in _BACKTICK_RE.findall(rest) if t.strip()]
    tokens = backticked if backticked else rest.replace(",", " ").split()
    for tok in tokens:
        tok = tok.strip("`()[];,.")
        if not tok:
            continue
        if tok.endswith(".lean") and rel_file is None:
            cand = (game_dir / tok) if tok.startswith(("./", "../")) else (resolved_root / tok)
            try:
                rel_file = cand.resolve().relative_to(resolved_root).as_posix()
            except ValueError:
                rel_file = tok
        elif re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*", tok):
            decl_name = tok
    return rel_file, decl_name


class WitnessIndex:
    """Index of parsed modules and checked negative witnesses for fast lookup."""

    def __init__(self, root: Path) -> None:
        self.root = root.resolve()
        self.modules: dict[str, ParsedModule] = {}
        self.witnesses_by_ident: dict[str, list[WitnessDecl]] = defaultdict(list)
        self.all_checked_decls: dict[str, list[str]] = defaultdict(list)
        self.parse_errors: list[str] = []
        self.all_tests_loaded: bool = False

    def load(self, rel_path: str, *, extract_games: bool = True) -> ParsedModule | None:
        if rel_path in self.modules:
            return self.modules[rel_path]
        path = (self.root / rel_path).resolve()
        try:
            path.relative_to(self.root)
        except ValueError:
            return None
        if not path.is_file() or path.is_symlink():
            return None
        try:
            mod = parse_module(rel_path, path.read_text(encoding="utf-8"), extract_games=extract_games)
        except ValueError as err:
            self.parse_errors.append(f"{rel_path}: cannot parse Lean syntax ({err})")
            return None
        self.modules[rel_path] = mod
        for w in mod.witnesses:
            for ident in w.sig_idents | w.all_idents:
                self.witnesses_by_ident[ident].append(w)
        for name in mod.checked_decl_names:
            self.all_checked_decls[name].append(rel_path)
        return mod

    def load_matching_test_files(self, needles: set[str]) -> None:
        """Load test files under `CslibFrontierTests/Crypto/` whose raw text mentions any needle."""
        if self.all_tests_loaded:
            return
        test_dir = self.root / CRYPTO_TESTS_DIR
        if not test_dir.is_dir() or not needles:
            return
        needle_tuple = tuple(sorted(needles))
        for path in sorted(test_dir.rglob("*.lean")):
            if path.is_symlink():
                continue
            rel = path.relative_to(self.root).as_posix()
            if rel in self.modules:
                continue
            raw = path.read_text(encoding="utf-8")
            if any(n in raw for n in needle_tuple):
                try:
                    mod = parse_module(rel, raw, extract_games=False)
                except ValueError as err:
                    self.parse_errors.append(f"{rel}: cannot parse Lean syntax ({err})")
                    continue
                self.modules[rel] = mod
                for w in mod.witnesses:
                    for ident in w.sig_idents | w.all_idents:
                        self.witnesses_by_ident[ident].append(w)
                for name in mod.checked_decl_names:
                    self.all_checked_decls[name].append(rel)


def _path_to_module(rel_path: str) -> str:
    return rel_path.removesuffix(".lean").replace("/", ".")


def _subsystem_import_prefixes(local_scope: set[str]) -> tuple[str, ...]:
    """Module prefixes identifying the Crypto subsystem of a game and its sibling modules."""
    prefixes: set[str] = set()
    for rel in local_scope:
        if not rel.startswith(CRYPTO_DIR + "/"):
            continue
        mod = _path_to_module(rel)
        prefixes.add(mod)
        parts = mod.split(".")
        # For `CslibFrontier.Crypto.<Area>.<Subsystem>.<Leaf>`, also allow hub imports of
        # `CslibFrontier.Crypto.<Area>.<Subsystem>`.
        if len(parts) >= 5:
            prefixes.add(".".join(parts[:4]))
    return tuple(sorted(prefixes))


def _witness_allowed_for_game(
    index: WitnessIndex,
    w: WitnessDecl,
    game: GameDef,
    local_scope: set[str],
    subsystem_prefixes: tuple[str, ...],
    extra_scope_files: set[str],
) -> bool:
    if w.file in local_scope:
        return True
    if not (w.file.startswith(CRYPTO_TESTS_DIR + "/") or w.file in extra_scope_files):
        return False
    # Require any external file (whether in `CslibFrontierTests/Crypto/` or another PR file) to
    # import the game's module/subsystem or explicitly qualify `game.full_name`, preventing
    # generic short names like `realExperiment` from matching unrelated subsystems.
    mod = index.modules.get(w.file)
    if mod is None:
        return False
    for imp in mod.imports:
        if any(imp == p or imp.startswith(p + ".") or p.startswith(imp + ".") for p in subsystem_prefixes):
            return True
    return game.full_name in w.sig_idents or game.full_name in w.all_idents


def audit_game(
    root: Path,
    index: WitnessIndex,
    game: GameDef,
    *,
    extra_scope_files: set[str] | None = None,
) -> GameAudit:
    """Verify whether `game` has a checked negative witness or valid annotation."""
    if game.annotation_kind == "exempt":
        return GameAudit(
            game=game,
            status="exempt",
            witness_kind="exempt",
            witness_ref=game.annotation_value,
        )

    if game.annotation_kind == "ref":
        ref_file, ref_decl = _parse_annotation_target(root, game.file, game.annotation_value)
        if not ref_decl:
            return GameAudit(
                game=game,
                status="invalid_ref",
                message=(
                    f"security game `{game.full_name}`: `-- negative-witness: "
                    f"{game.annotation_value}` does not name a valid Lean declaration"
                ),
            )
        if ref_file is not None:
            mod = index.load(ref_file, extract_games=False)
            if mod is None:
                return GameAudit(
                    game=game,
                    status="invalid_ref",
                    message=(
                        f"security game `{game.full_name}`: referenced negative-witness file "
                        f"`{ref_file}` does not exist"
                    ),
                )
            if ref_decl in mod.checked_decl_names:
                return GameAudit(
                    game=game,
                    status="witnessed",
                    witness_kind="annotated",
                    witness_ref=f"{ref_file} ({ref_decl})",
                )
            return GameAudit(
                game=game,
                status="invalid_ref",
                message=(
                    f"security game `{game.full_name}`: referenced negative witness `{ref_decl}` "
                    f"was not found as a sorry-free declaration in `{ref_file}`"
                ),
            )
        # No file specified: search loaded modules and matching test files.
        index.load_matching_test_files({ref_decl.rsplit(".", 1)[-1]})
        files = index.all_checked_decls.get(ref_decl, [])
        if files:
            return GameAudit(
                game=game,
                status="witnessed",
                witness_kind="annotated",
                witness_ref=f"{files[0]} ({ref_decl})",
            )
        return GameAudit(
            game=game,
            status="invalid_ref",
            message=(
                f"security game `{game.full_name}`: referenced negative witness `{ref_decl}` "
                "was not found as a sorry-free declaration"
            ),
        )

    local_scope: set[str] = {game.file, *_sibling_files(root, game.file)}
    extra = extra_scope_files or set()

    for rel in sorted(local_scope | extra):
        index.load(rel, extract_games=False)

    # Collect linked security predicates / advantage wrappers in local scope whose body mentions
    # `game`.
    game_names = {game.full_name, game.short_name}
    linked_preds: set[str] = set()
    for rel in sorted(local_scope):
        mod = index.modules.get(rel)
        if mod is None:
            continue
        for pred_full, (pred_short, body_idents) in mod.pred_bodies.items():
            if body_idents & game_names:
                linked_preds.add(pred_full)
                linked_preds.add(pred_short)

    # Load test files mentioning either the game or any linked security predicate.
    index.load_matching_test_files({game.short_name} | {p.rsplit(".", 1)[-1] for p in linked_preds})
    subsystem_prefixes = _subsystem_import_prefixes(local_scope)

    # 1. Direct attack / inline example referencing the game in its signature (or proof body
    #    for `private example` / attack theorems).
    for ident in (game.full_name, game.short_name):
        for w in index.witnesses_by_ident.get(ident, ()):
            if not _witness_allowed_for_game(index, w, game, local_scope, subsystem_prefixes, extra):
                continue
            if not (w.sig_idents & game_names or (w.keyword == "example" and w.all_idents & game_names)):
                continue
            kind = "inline_example" if (w.keyword == "example" and w.file == game.file) else "direct"
            return GameAudit(game=game, status="witnessed", witness_kind=kind, witness_ref=w.label)

    # 2. Refutation / positive advantage witness on a linked security predicate or advantage def.
    for pred in sorted(linked_preds):
        for w in index.witnesses_by_ident.get(pred, ()):
            if not _witness_allowed_for_game(index, w, game, local_scope, subsystem_prefixes, extra):
                continue
            if w.sig_idents & linked_preds:
                kind = (
                    "inline_example"
                    if (w.keyword == "example" and w.file == game.file)
                    else "via_predicate"
                )
                return GameAudit(game=game, status="witnessed", witness_kind=kind, witness_ref=w.label)

    # 3. Direct refutation/attack theorem whose proof body reduces to `game` (e.g. `not_..._const`
    #    calling a lemma about `game` in a test file).
    for ident in (game.full_name, game.short_name):
        for w in index.witnesses_by_ident.get(ident, ()):
            if not _witness_allowed_for_game(index, w, game, local_scope, subsystem_prefixes, extra):
                continue
            if w.all_idents & game_names:
                return GameAudit(
                    game=game, status="witnessed", witness_kind="direct", witness_ref=w.label
                )

    return GameAudit(
        game=game,
        status="missing",
        message=(
            f"security game `{game.full_name}` has no checked negative witness (add an attack "
            "proving advantage `= 1` / `> 0`, a `¬ Secure` refutation, an inline `private example`, "
            "or a `-- negative-witness: <target>` / `-- negative-witness: exempt (<reason>)` comment)"
        ),
    )


def check_ratchet(root: Path, base_ref: str) -> tuple[list[GameAudit], list[str], int]:
    """Audit newly added canonical security games since `base_ref`."""
    resolved_root = root.resolve()
    cmp_base = comparison_base(resolved_root, base_ref)
    changed_crypto, all_changed = changed_crypto_files(resolved_root, cmp_base)
    if not changed_crypto:
        return [], [], 0

    index = WitnessIndex(resolved_root)
    new_games: list[GameDef] = []
    scanned = 0

    for cur_rel, base_rel in changed_crypto:
        cur_path = resolved_root / cur_rel
        if not cur_path.is_file() or cur_path.is_symlink():
            continue
        scanned += 1
        mod = index.load(cur_rel, extract_games=True)
        if mod is None or not mod.games:
            continue
        base_game_names: set[str] = set()
        if base_rel is not None:
            shown = _git(resolved_root, "show", f"{cmp_base}:{base_rel}")
            if shown.returncode:
                sys.exit(f"git show {cmp_base}:{base_rel} failed: {shown.stderr.strip()}")
            try:
                base_mod = parse_module(base_rel, shown.stdout, extract_games=True)
                base_game_names = {g.full_name for g in base_mod.games}
            except ValueError:
                base_game_names = set()
        for game in mod.games:
            if game.full_name not in base_game_names:
                new_games.append(game)

    audits = [
        audit_game(resolved_root, index, game, extra_scope_files=all_changed)
        for game in new_games
    ]
    return audits, index.parse_errors, scanned


def scan_all(root: Path) -> tuple[list[GameAudit], list[str], int]:
    """Audit all canonical security games across `CslibFrontier/Crypto/`."""
    resolved_root = root.resolve()
    crypto_base = resolved_root / CRYPTO_DIR
    if not crypto_base.is_dir():
        return [], [], 0

    index = WitnessIndex(resolved_root)
    all_games: list[GameDef] = []
    scanned = 0

    for path in sorted(crypto_base.rglob("*.lean")):
        if path.is_symlink():
            continue
        scanned += 1
        rel = path.relative_to(resolved_root).as_posix()
        mod = index.load(rel, extract_games=True)
        if mod is not None:
            all_games.extend(mod.games)

    # Pre-load all Crypto test files once for full-tree report speed.
    test_base = resolved_root / CRYPTO_TESTS_DIR
    if test_base.is_dir():
        for path in sorted(test_base.rglob("*.lean")):
            if path.is_symlink():
                continue
            rel = path.relative_to(resolved_root).as_posix()
            index.load(rel, extract_games=False)
    index.all_tests_loaded = True

    audits = [audit_game(resolved_root, index, game) for game in all_games]
    return audits, index.parse_errors, scanned


def write_json(target: str, payload: dict) -> None:
    rendered = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    if target == "-":
        sys.stdout.write(rendered)
    else:
        path = Path(target)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(rendered, encoding="utf-8")


def build_json_payload(
    mode: str,
    audits: list[GameAudit],
    parse_errors: list[str],
    files_scanned: int,
) -> dict:
    by_status = Counter(a.status for a in audits)
    by_kind = Counter(a.witness_kind for a in audits if a.witness_kind)
    failing = [a for a in audits if a.status in ("missing", "invalid_ref")]
    return {
        "schema_version": 1,
        "tool": "check_negative_witnesses",
        "mode": mode,
        "summary": {
            "files_scanned": files_scanned,
            "games_checked": len(audits),
            "witnessed": by_status["witnessed"],
            "exempt": by_status["exempt"],
            "missing": by_status["missing"],
            "invalid_ref": by_status["invalid_ref"],
            "parse_errors": len(parse_errors),
            "by_witness_kind": dict(sorted(by_kind.items())),
            "ok": not failing and not parse_errors,
        },
        "parse_errors": parse_errors,
        "games": [
            {
                "file": a.game.file,
                "line": a.game.line,
                "declaration": a.game.full_name,
                "keyword": a.game.keyword,
                "status": a.status,
                "witness_kind": a.witness_kind,
                "witness_ref": a.witness_ref,
                "message": a.message,
            }
            for a in audits
        ],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--base",
        default=None,
        help="ratchet mode: require negative witnesses for games added since REF (default: origin/main)",
    )
    mode.add_argument(
        "--all",
        action="store_true",
        help="audit all security games under CslibFrontier/Crypto/ and fail if any lack witnesses",
    )
    mode.add_argument(
        "--report",
        action="store_true",
        help="report negative-witness coverage across CslibFrontier/Crypto/ and exit 0",
    )
    parser.add_argument(
        "--json",
        nargs="?",
        const="-",
        metavar="FILE",
        help="write machine-readable JSON to FILE (or stdout when omitted or '-')",
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root (for tests)")
    args = parser.parse_args(argv)

    if args.report:
        mode_name = "report"
        audits, parse_errors, scanned = scan_all(args.root)
    elif args.all:
        mode_name = "all"
        audits, parse_errors, scanned = scan_all(args.root)
    else:
        mode_name = "base"
        base_ref = args.base if args.base is not None else "origin/main"
        audits, parse_errors, scanned = check_ratchet(args.root, base_ref)

    failing = [a for a in audits if a.status in ("missing", "invalid_ref")]

    if args.json is not None:
        write_json(args.json, build_json_payload(mode_name, audits, parse_errors, scanned))

    if args.json != "-":
        if args.report:
            by_status = Counter(a.status for a in audits)
            by_kind = Counter(a.witness_kind for a in audits if a.witness_kind)
            kind_str = ", ".join(f"{k}: {by_kind[k]}" for k in sorted(by_kind))
            summary = (
                f"Negative witness report: {len(audits)} game(s) across {scanned} file(s) "
                f"({by_status['witnessed']} witnessed, {by_status['exempt']} exempt, "
                f"{by_status['missing']} missing, {by_status['invalid_ref']} invalid ref)"
            )
            print(f"{summary} [{kind_str}]." if kind_str else f"{summary}.")
            for err in parse_errors:
                print(f"WARNING: {err}", file=sys.stderr)
        elif parse_errors or failing:
            for err in parse_errors:
                print(f"ERROR: {err}", file=sys.stderr)
            if failing:
                print(
                    f"Negative witness check ({mode_name}) failed: {len(failing)} game(s) "
                    "without a verified negative witness:",
                    file=sys.stderr,
                )
                for a in failing:
                    print(f"  {a.game.file}:{a.game.line} [{a.status}] {a.message}", file=sys.stderr)
        else:
            print(
                f"Negative witness check ({mode_name}): passed "
                f"({scanned} file(s) checked, {len(audits)} new game(s), all witnessed)."
            )

    if args.report:
        return 0
    return 1 if (failing or parse_errors) else 0


if __name__ == "__main__":
    sys.exit(main())
