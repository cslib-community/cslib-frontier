#!/usr/bin/env python3
"""Three narrow lints for the Lean files a change adds or modifies.

Usage: python3 scripts/check_changed_files.py [--base REF] [--no-build-check | --source-only]

Only new or changed files are checked, so an existing file is brought in line when it is next
touched. Changes are taken against the merge base of REF (default `origin/main`) and the working
tree, untracked files included; when there is no merge base, as in CI's shallow checkout, against
REF itself.

1. Module-doc names. In a changed module under `CslibFrontier/`, each backquoted name that heads a
   bullet of a "Main …" section of the module docstring (the names before the bullet's first
   colon) must name a declaration: one that some library or test module defines or refers to,
   matched exactly or as a suffix on a component boundary. Names of tactics, attributes
   and other syntax that the library declares (`syntax`, `macro`, `elab`,
   `declare_aesop_rule_sets`, `register_simp_attr`) also count, as do the upstream names in
   `UPSTREAM_SYNTAX`. Backquoted text that is not an identifier, such as notation or a pattern
   like `foo_*`, is not checked. Declarations come from the `.ilean` files of `lake build`
   (and `lake test`); stale outputs are refused unless `--no-build-check` is given.
   This is a post-build audit; the default freshness probe invokes Lake and may materialize
   dependencies.
2. New test files. A new file under `CslibFrontierTests/` (or another test library in
   `TEST_DIRS`) must start with a `module` header (or carry a standalone
   `-- module: exempt (<reason>)` line comment for intentional internal, metaprogramming or axiom
   tests per `CONTRIBUTING.md`), carry a standalone `-- upstream: local-only (<reason>)` marker
   (such as `-- upstream: local-only (tests)`), and must not have examples where every one of them
   is `example … := name` (or `:= by exact name`) for a name other than `rfl`, `trivial` and the
   like (`EVALUATION`): such a line only restates a signature, which is not a test (CONTRIBUTING,
   review criterion 8).
3. Section-level `@[expose]`. A new or changed library or test file fails when an
   `@[expose] … section` header has nothing to expose: no public defining command (or command that
   may generate one, `DEFINING_COMMANDS`) appears inside that section's scope, so the attribute
   changes no declaration and only suggests that bodies are exported. Write `public section`
   instead. Abbreviations, instances and structures count as definitions here, to stay
   conservative; `private` declarations, `meta import`, and bare identifier occurrences do not.

`--source-only` runs lints 2 and 3, which read only the changed sources, and skips lint 1;
`scripts/check.sh --quick` uses it.
"""

from __future__ import annotations

import argparse
import bisect
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# The test libraries' source directories (`lakefile.toml`).
TEST_DIRS = ("CslibFrontierTests/", "CslibFrontierKiCadTests/")
sys.path.insert(0, str(ROOT / "scripts"))
import lean_outputs as lo  # noqa: E402
from check_hygiene import extract_docstrings  # noqa: E402
from proof_lengths import command_starts, masks, signature_end  # noqa: E402
from upstream import comment_spans, upstream_markers  # noqa: E402

try:
    from scripts.ci.select_guide import AmbiguousHeader, parse_header_details_text  # noqa: E402
except ModuleNotFoundError:
    _CI_DIR = str(Path(__file__).resolve().parent / "ci")
    if _CI_DIR not in sys.path:
        sys.path.insert(0, _CI_DIR)
    from select_guide import AmbiguousHeader, parse_header_details_text  # noqa: E402

# Lean's identifiers (`Lean.isIdFirst`, `Lean.isIdRest`), with `«…»` escapes; dot-separated.
_ID_FIRST = ("A-Za-z_α-κμ-ωΑ-ΟΡ-΢Τ-Ω"
             "ϊ-ϻἀ-῾℀-⅏\U0001d49c-\U0001d59f")
_ID_REST = _ID_FIRST + "0-9'!?₀-₉ₐ-ₜᵢ-ᵪⱼ"
_COMPONENT = f"(?:[{_ID_FIRST}][{_ID_REST}]*|«[^»\n]*»)"
NAME = re.compile(rf"{_COMPONENT}(?:\.{_COMPONENT})*")

# Tactic and attribute names from Lean and Mathlib that module docs may list.
UPSTREAM_SYNTAX = {"aesop", "decide", "fun_prop", "gcongr", "grind", "norm_num", "omega",
                   "positivity", "simp"}
# A `syntax`, `macro` or `elab` command whose syntax begins with an atom, such as
# `syntax (name := foo) "fo_simp" … : tactic`, `public macro "ppt" : tactic`, or
# `scoped macro "ppt" : tactic`.
_SYNTAX_PREFIX = r"^(?:@\[[^\]\n]*\][ \t]*)*(?:(?:public|private|scoped|local|meta)[ \t]+)*"
SYNTAX_ATOM = re.compile(
    _SYNTAX_PREFIX + r"(?:syntax|macro|elab)\b(?:\s*\([^()\n]*\))*\s*\"([^\"\n]+)\"", re.M)
RULE_SETS = re.compile(_SYNTAX_PREFIX + r"declare_aesop_rule_sets[ \t]*\[([^\]\n]*)\]", re.M)
SIMP_ATTR = re.compile(_SYNTAX_PREFIX + r"register_simp_attr[ \t]+(\S+)", re.M)

EXAMPLE = re.compile(r"(?:@\[[^\]\n]*\]\s*)*(?:(?:private|noncomputable)\s+)*example\b")
RESTATEMENT = re.compile(rf"(?:by\s+exact\s+)?@?({NAME.pattern})")
# Bodies that check the statement by evaluation, or prove it outright: concrete tests.
EVALUATION = {"rfl", "Eq.refl", "Iff.rfl", "HEq.rfl", "le_rfl", "trivial", "True.intro"}


# --- Changed files ------------------------------------------------------------------------------

def git(root: Path, *args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True)


def comparison_base(root: Path, ref: str) -> str:
    """The merge base of `ref` and `HEAD`, or `ref` itself when there is none."""
    resolved = git(root, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    if resolved.returncode:
        sys.exit(f"cannot resolve the comparison base {ref}: {resolved.stderr.strip()}")
    base = git(root, "merge-base", resolved.stdout.strip(), "HEAD").stdout.strip()
    return base or resolved.stdout.strip()


def changed_files(root: Path, ref: str) -> tuple[list[str], list[str]]:
    """The added and the modified files (repository-relative paths) between the merge base of
    `ref` and `HEAD`, or `ref` itself when there is none, and the working tree."""
    base = comparison_base(root, ref)
    diff = git(root, "diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base, "--")
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    fields = diff.stdout.split("\0")
    added, modified = [], []
    for status, path in zip(fields[0::2], fields[1::2]):
        if status == "A":
            added.append(path)
        elif status in ("M", "T"):
            modified.append(path)
    untracked = git(root, "ls-files", "--others", "--exclude-standard", "-z")
    added += [path for path in untracked.stdout.split("\0") if path]
    return sorted(added), sorted(modified)


# --- Module-doc names ---------------------------------------------------------------------------

MAIN_SECTION = re.compile(r"^##\s+Main\b", re.M)
BULLET = re.compile(r"^(\s*)[*-]\s+")
DOC_NAME = re.compile(r"@?[^\s`()\[\]{},;:]*[A-Za-z][^\s`()\[\]{},;:]*")


def doc_blocks(text: str) -> list[str]:
    """Read complete module docstrings, excluding examples in literals and ordinary comments."""
    return [body for start, body in extract_docstrings(text) if text[start - 3:start] == "/-!"]


def _bullet_code_spans(item: str) -> list[str]:
    """Return CommonMark code spans in `item` before its first unquoted `:` in linear/O(n log n)
    time, handling multi-backtick spans such as `` ``foo_bar`` ``."""
    n = len(item)
    runs_by_len: dict[int, list[int]] = defaultdict(list)
    k = 0
    while k < n:
        if item[k] == "`":
            start = k
            while k < n and item[k] == "`":
                k += 1
            runs_by_len[k - start].append(start)
        else:
            k += 1
    spans: list[str] = []
    i = 0
    while i < n:
        if item[i] == ":":
            break
        if item[i] == "`":
            start = i
            while i < n and item[i] == "`":
                i += 1
            ticks = i - start
            positions = runs_by_len[ticks]
            idx = bisect.bisect_right(positions, start)
            if idx < len(positions):
                close_pos = positions[idx]
                span = item[i:close_pos]
                if len(span) >= 2 and span[0] == " " and span[-1] == " " and span.strip(" "):
                    span = span[1:-1]
                spans.append(span)
                i = close_pos + ticks
        else:
            i += 1
    return spans


def listed_names(doc: str) -> list[str]:
    """Names listed in the "Main …" sections of a module docstring: the backquoted names before
    the first colon (outside backquotes) of each bullet."""
    names = []
    for section in re.split(r"^(?=#)", doc, flags=re.M):
        if not MAIN_SECTION.match(section):
            continue
        items: list[str | None] = []
        for line in section.splitlines()[1:]:
            if BULLET.match(line):
                items.append(BULLET.sub("", line, count=1))
            elif items and items[-1] is not None and line.startswith(" ") and line.strip():
                items[-1] += " " + line.strip()
            else:
                items.append(None)
        for item in filter(None, items):
            names += [token.lstrip("@.") for token in _bullet_code_spans(item)
                      if DOC_NAME.fullmatch(token)]
    return names


def syntax_names(text: str) -> set[str]:
    """Names of the tactics, attributes, rule sets and simp sets a source file declares."""
    # `code` masks comments while keeping `"atom"` literals; `masked` also masks string/char
    # literals so declarations embedded inside raw strings are ignored.
    code, masked = masks(text)
    names = {m.group(1).strip() for m in SYNTAX_ATOM.finditer(code) if masked[m.start()] != " "}
    for block in RULE_SETS.findall(masked):
        names |= {name.strip() for name in block.split(",")}
    names |= set(SIMP_ATTR.findall(masked))
    return names - {""}


def known_names(ileans: dict[str, dict]) -> dict[str, set[str]]:
    """Every constant some module defines or refers to, without a private prefix, by its last
    component."""
    names: set[str] = set()
    for ilean in ileans.values():
        names.update(ilean.get("decls", ()))
        names.update(name for name, _, _ in lo.constant_references(ilean))
    by_last: dict[str, set[str]] = defaultdict(set)
    for name in names:
        plain = re.sub(r"^_private\..*?\.0\.", "", name)
        by_last[plain.rsplit(".", 1)[-1]].add(plain)
    return by_last


def resolves(token: str, by_last: dict[str, set[str]]) -> bool:
    return any(name == token or name.endswith("." + token)
               for name in by_last.get(token.rsplit(".", 1)[-1], ()))


def listed_identifiers(text: str) -> list[str]:
    """The identifiers listed in the "Main …" sections of a source file's module docstrings."""
    return [token for doc in doc_blocks(text) for token in listed_names(doc)
            if NAME.fullmatch(token)]


def unresolved_doc_names(rel: str, text: str, by_last: dict[str, set[str]],
                         syntax: set[str]) -> list[str]:
    errors = []
    mod_docs = [(start, body) for start, body in extract_docstrings(text)
                if text[start - 3:start] == "/-!"]
    for token in dict.fromkeys(listed_identifiers(text)):
        if token in syntax or token in UPSTREAM_SYNTAX or resolves(token, by_last):
            continue
        pat = re.compile(rf"(?<!`)(`+)(?!`) ?[@.]*{re.escape(token)} ?\1(?!`)")
        offset = 0
        for start, body in mod_docs:
            if m := pat.search(body):
                offset = start + m.start()
                break
        else:
            if m := pat.search(text):
                offset = m.start()
        errors.append(f"{rel}:{text.count(chr(10), 0, offset) + 1}: `{token}` is listed in a "
                      "\"Main …\" section of the module docstring but names no declaration")
    return errors


def check_doc_names(root: Path, modules: list[str], load_ileans) -> list[str]:
    """Check the listed names of the given library source files (repository-relative paths)."""
    texts = {rel: (root / rel).read_text(encoding="utf-8") for rel in modules}
    if not any(map(listed_identifiers, texts.values())):
        return []
    by_last = known_names(load_ileans())
    syntax = set().union(*(syntax_names(p.read_text(encoding="utf-8"))
                           for p in sorted((root / "CslibFrontier").rglob("*.lean"))))
    return [error for rel, text in texts.items()
            for error in unresolved_doc_names(rel, text, by_last, syntax)]


# --- New test files -----------------------------------------------------------------------------

LOCAL_ONLY_MARKER = re.compile(r"local-only\s+\([^)]*\S[^)]*\)")
MODULE_EXEMPT_MARKER = re.compile(r"^--\s*module:\s*exempt\s+\((?P<reason>[^)]+)\)\s*$")
MODULE_HEADER_FALLBACK = re.compile(r"\A\s*module(?![\w'!?])")


def has_module_header(text: str) -> bool:
    """Whether a Lean source file starts with the `module` header keyword."""
    try:
        has_module, _ = parse_header_details_text(text, resolve_module_paths=False)
        return has_module
    except AmbiguousHeader:
        return bool(MODULE_HEADER_FALLBACK.search(masks(text)[1]))


def has_module_exempt_marker(text: str) -> bool:
    """Whether `text` carries a standalone `-- module: exempt (<reason>)` line comment with a
    non-empty reason (outside block comments and string literals)."""
    for start, end in comment_spans(text):
        line_start = text.rfind("\n", 0, start) + 1
        if text[line_start:start].strip():
            continue
        match = MODULE_EXEMPT_MARKER.fullmatch(text[start:end])
        if match and match.group("reason").strip():
            return True
    return False


def example_bodies(text: str) -> list[str | None]:
    """The body of each `example` in a source file, after its top-level `:=`, with comments
    and literals masked; `None` for an example written with `where` or equation clauses."""
    syntax = masks(text)[1]
    starts = command_starts(syntax)
    bodies: list[str | None] = []
    for start, end in zip(starts, starts[1:] + [len(syntax)]):
        if not EXAMPLE.match(syntax, start):
            continue
        command = syntax[start:end]
        try:
            stop, body = signature_end(command)
        except ValueError:
            bodies.append(None)
            continue
        bodies.append(command[body:].strip() if command[stop:body] == ":=" else None)
    return bodies


def restatement_only(text: str) -> bool:
    """Whether a test file has examples and each only restates a declaration's signature."""
    matches = [body and RESTATEMENT.fullmatch(body) for body in example_bodies(text)]
    return bool(matches) and all(m and m[1] not in EVALUATION for m in matches)


def check_new_tests(root: Path, added: list[str]) -> list[str]:
    errors: list[str] = []
    for rel in added:
        if not (rel.startswith(TEST_DIRS) and rel.endswith(".lean")):
            continue
        text = (root / rel).read_text(encoding="utf-8")
        if not has_module_header(text) and not has_module_exempt_marker(text):
            errors.append(
                f"{rel}: new test file must start with a `module` header "
                "(or carry a standalone `-- module: exempt (<reason>)` marker for intentional "
                "internal, metaprogramming or axiom tests; policy/build-and-files.md, File rules)"
            )
        markers = upstream_markers(text)
        if not markers:
            errors.append(
                f"{rel}: new test file is missing a standalone `-- upstream: local-only (<reason>)` "
                "marker; add `-- upstream: local-only (tests)` "
                "(policy/build-and-files.md, File rules)"
            )
        else:
            for status in markers:
                if not LOCAL_ONLY_MARKER.fullmatch(status):
                    errors.append(
                        f"{rel}: new test file has invalid `-- upstream: {status}` marker; "
                        "add `-- upstream: local-only (tests)` (or another `local-only (<reason>)`)"
                    )
        if restatement_only(text):
            errors.append(
                f"{rel}: every example only restates a declaration (`example … := name`); test a "
                "concrete instance instead: a small input, a run or a counterexample"
            )
    return errors


# --- Section-level `@[expose]` ------------------------------------------------------------------

_SCOPE_NAME = r"(?:[^ \t«\n]|«[^»\n]*»)+"
_EXPOSE_ATTR = re.compile(r"(?<![\w'!?])expose(?![\w'!?])")
_NAMESPACE_CMD = re.compile(rf"^namespace(?![\w'!?])[ \t]+({_SCOPE_NAME})")
_SECTION_CMD = re.compile(rf"^section(?![\w'!?])(?:[ \t]+({_SCOPE_NAME}))?")
_MUTUAL_CMD = re.compile(r"^mutual(?![\w'!?])")
_END_CMD = re.compile(rf"^end(?![\w'!?])(?:[ \t]+({_SCOPE_NAME}))?")
_PREFIX_CMD = re.compile(
    r"^(?:open(?:[ \t]+scoped)?|set_option|attribute|universe|variable|include|omit)(?![\w'!?])")
_RESERVED_PREFIX_CMD = re.compile(
    r"^(?:open(?:[ \t]+scoped)?|set_option|attribute|universe|variable)(?![\w'!?])")
_IN_OR_BRACKET = re.compile(r"[([{⟨⦃)\]}⟩⦄]|(?<![\w'!?«.`])in(?![\w'!?»])")
_LEADING_IN = re.compile(r"^in(?![\w'!?»])")
_MODIFIER_HEAD = re.compile(
    r"^(public|private|protected|noncomputable|partial|unsafe|nonrec|scoped|local|meta)\b[ \t]*")
_CMD_HEAD = re.compile(r"^([#A-Za-z_][\w']*)")
_DERIVING_INSTANCE = re.compile(r"^deriving[ \t]+instance\b")

# Top-level (or `mutual`-level) non-private commands that declare, or may generate, a public
# definition (or derived instance) that could read an enclosing `@[expose]` section attribute.
DEFINING_COMMANDS = frozenset({
    "def", "abbrev", "instance", "opaque", "structure", "class", "inductive", "coinductive",
    "irreducible_def", "alias", "deriving",
    "notation", "local_notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "macro", "macro_rules", "syntax", "elab", "elab_rules",
    "initialize", "builtin_initialize", "simproc", "dsimproc",
    "register_option", "register_simp_attr", "register_label_attr",
    "initialize_simps_projections", "unif_hint", "seal", "unseal",
    "run_cmd", "run_elab", "run_meta", "#eval", "recall",
    "enc_structure", "dec_structure", "dec_inductive", "port_equiv",
    "mk_iff_of_inductive_prop",
})

# Reserved/command-only heads that cannot start a proof or term continuation line; used to break
# out of `decl_base_indent` when an indented command follows a `theorem`/`lemma`/etc.
_UNAMBIGUOUS_COMMAND_HEADS = frozenset({
    "namespace", "section", "mutual", "end",
    "theorem", "lemma", "example", "axiom",
    "def", "abbrev", "instance", "opaque", "structure", "class", "inductive", "coinductive",
    "irreducible_def", "notation", "local_notation", "infix", "infixl", "infixr",
    "macro", "macro_rules", "syntax", "elab", "elab_rules",
    "initialize", "builtin_initialize", "simproc", "dsimproc",
    "register_option", "register_simp_attr", "register_label_attr",
    "initialize_simps_projections", "unif_hint",
    "run_cmd", "run_elab", "run_meta", "#eval",
    "enc_structure", "dec_structure", "dec_inductive", "port_equiv",
    "mk_iff_of_inductive_prop",
})


def _split_scope_name(name: str) -> list[str]:
    """Split a dotted Lean scope name on `.` outside `«…»` guillemet escapes."""
    parts: list[str] = []
    start, in_guillemet = 0, False
    for idx, ch in enumerate(name):
        if ch == "«":
            in_guillemet = True
        elif ch == "»":
            in_guillemet = False
        elif ch == "." and not in_guillemet:
            parts.append(name[start:idx])
            start = idx + 1
    parts.append(name[start:])
    return [p for p in parts if p]


def _consume_attr_block(s: str, pos: int, depth: int) -> tuple[int, int, bool]:
    """Advance from `pos` through a `@[...]` attribute block starting at bracket `depth >= 1`.
    Returns `(new_pos, new_depth, saw_expose)` where `saw_expose` is True if `expose` appeared
    at top-level attribute depth 1."""
    top_chunks: list[str] = []
    n = len(s)
    while pos < n and depth > 0:
        ch = s[pos]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                pos += 1
                break
        elif depth == 1:
            top_chunks.append(ch)
        pos += 1
    return pos, depth, bool(_EXPOSE_ATTR.search("".join(top_chunks)))


def _find_top_level_in(s: str) -> tuple[int, int] | None:
    """Find the first standalone `in` keyword in `s` outside `()`, `[]`, `{}`, `⟨⟩`, `⦃⦄`."""
    depth = 0
    for m in _IN_OR_BRACKET.finditer(s):
        tok = m.group(0)
        if tok in "([{⟨⦃":
            depth += 1
        elif tok in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            return m.start(), m.end()
    return None


def _strip_command_header(
    line: str,
) -> tuple[set[str], str, bool, int, bool]:
    """Strip leading `@[...]` attributes (handling nested brackets), same-line
    `open/set_option/... in` prefixes, and declaration modifiers from a masked command line.
    Returns `(modifiers, remaining, saw_expose, unclosed_attr_depth, started_unclosed_prefix)`."""
    rest = line
    saw_expose = False
    while True:
        prev = rest
        while rest.startswith("@["):
            pos, depth, exp = _consume_attr_block(rest, 2, 1)
            saw_expose = saw_expose or exp
            if depth > 0:
                return set(), "", saw_expose, depth, False
            rest = rest[pos:].lstrip()
        while _PREFIX_CMD.match(rest):
            in_span = _find_top_level_in(rest)
            if in_span is None:
                return set(), "", saw_expose, 0, True
            rest = rest[in_span[1]:].lstrip()
        if rest == prev:
            break
    mods: set[str] = set()
    while m_mod := _MODIFIER_HEAD.match(rest):
        mods.add(m_mod.group(1))
        rest = rest[m_mod.end():]
    return mods, rest, saw_expose, 0, False


def _starts_unambiguous_command(stripped: str) -> bool:
    """Whether an indented masked line begins an unmistakable Lean command (never a proof or term
    continuation), so it should break out of an enclosing declaration's `decl_base_indent`."""
    if stripped.startswith("@["):
        return True
    _, rest, _, unclosed_attr, unclosed_prefix = _strip_command_header(stripped)
    if unclosed_attr:
        return True
    if unclosed_prefix:
        return bool(_RESERVED_PREFIX_CMD.match(stripped))
    if not rest:
        return False
    head_m = _CMD_HEAD.match(rest)
    if not head_m:
        return False
    head = head_m.group(1)
    return (
        head in _UNAMBIGUOUS_COMMAND_HEADS
        or head.startswith("declare_")
        or bool(_DERIVING_INSTANCE.match(rest))
    )


def noop_expose_sections(text: str) -> list[int]:
    """Line numbers of `@[expose] … section` headers whose own scope contains no public defining
    declaration for the attribute to expose. In Lean v4.36+ only public `def`-kind declarations
    (and commands/deriving handlers that generate one) read `@[expose]`: it never changes a
    `theorem`, `lemma`, `example`, `private` declaration, `meta import`, or declarations outside
    the section. Comments and string literals are ignored."""
    syntax = masks(text)[1]
    if "expose" not in syntax or "section" not in syntax:
        return []
    # Each stack item is `[is_expose, start_line, has_defining]`.
    stack: list[list[int | bool]] = []
    noop_lines: list[int] = []
    decl_base_indent: int | None = None
    attr_depth = 0
    pending_expose = False
    pending_expose_line = 0
    pending_in_indent: int | None = None

    for lineno, raw in enumerate(syntax.splitlines(), 1):
        stripped = raw.strip()
        if not stripped:
            continue
        indent = len(raw) - len(raw.lstrip())
        rest = stripped

        # 1. Continue a multiline `@[...` attribute block.
        if attr_depth > 0:
            pos, attr_depth, exp = _consume_attr_block(rest, 0, attr_depth)
            if exp:
                pending_expose = True
                pending_expose_line = lineno
            if attr_depth > 0:
                continue
            rest = rest[pos:].lstrip()
            if not rest:
                continue
        # 2. Continue a multiline `open`/`set_option`/`attribute`/`universe`/`variable`/`include`/
        #    `omit` prefix awaiting `in`, unless a new command starts or indentation drops back.
        elif pending_in_indent is not None:
            if indent <= pending_in_indent and not _LEADING_IN.match(rest):
                pending_in_indent = None
            else:
                in_span = _find_top_level_in(rest)
                if in_span is not None:
                    pending_in_indent = None
                    rest = rest[in_span[1]:].lstrip()
                    if not rest:
                        continue
                elif _starts_unambiguous_command(rest):
                    pending_in_indent = None
                else:
                    continue

        # 3. Skip proof/term continuation lines indented deeper than their declaration, except
        #    when the line itself starts an unmistakable nested/indented Lean command.
        if decl_base_indent is not None:
            if indent > decl_base_indent and not _starts_unambiguous_command(rest):
                continue
            decl_base_indent = None

        mods, rest, saw_expose, unclosed_attr, started_prefix = _strip_command_header(rest)
        if saw_expose:
            pending_expose = True
            pending_expose_line = lineno
        if unclosed_attr:
            attr_depth = unclosed_attr
            continue
        if started_prefix:
            pending_expose = False
            pending_in_indent = indent
            continue
        if not rest:
            continue

        # 4. Dispatch scope commands after header stripping so `open ... in mutual`,
        #    `open ... in @[expose] public section`, and multiline `@[...]` headers work.
        if m := _SECTION_CMD.match(rest):
            is_expose = pending_expose
            start_line = pending_expose_line if is_expose else lineno
            pending_expose = False
            parts = _split_scope_name(m.group(1)) if m.group(1) else [""]
            for idx, _ in enumerate(parts):
                stack.append([is_expose and idx == 0, start_line, False])
            continue
        if m := _NAMESPACE_CMD.match(rest):
            pending_expose = False
            for _ in _split_scope_name(m.group(1)):
                stack.append([False, lineno, False])
            continue
        if _MUTUAL_CMD.match(rest):
            pending_expose = False
            stack.append([False, lineno, False])
            continue
        if m := _END_CMD.match(rest):
            pending_expose = False
            count = len(_split_scope_name(m.group(1))) if m.group(1) else 1
            for _ in range(count):
                if stack:
                    is_expose, start_line, has_def = stack.pop()
                    if is_expose and not has_def:
                        noop_lines.append(int(start_line))
            continue

        pending_expose = False
        head_m = _CMD_HEAD.match(rest)
        if not head_m:
            continue
        head = head_m.group(1)
        is_defining = head in DEFINING_COMMANDS or head.startswith("declare_")
        if is_defining and "private" not in mods:
            for entry in stack:
                if entry[0]:
                    entry[2] = True
        if is_defining or head in ("theorem", "lemma", "example", "axiom", "where"):
            decl_base_indent = indent

    while stack:
        is_expose, start_line, has_def = stack.pop()
        if is_expose and not has_def:
            noop_lines.append(int(start_line))
    return sorted(noop_lines)


def check_expose_sections(root: Path, changed: list[str]) -> list[str]:
    return [f"{rel}:{line}: this `@[expose]` section has no definition to expose; write `public "
            "section` (CONTRIBUTING.md, Public surface under the module system)"
            for rel in changed if rel.endswith(".lean")
            and rel.startswith(("CslibFrontier/", *TEST_DIRS))
            for line in noop_expose_sections((root / rel).read_text(encoding="utf-8"))]


# --- Driver -------------------------------------------------------------------------------------

def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="origin/main",
                        help="comparison ref; changes are taken from its merge base with HEAD")
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument("--no-build-check", action="store_true",
                         help="do not check that the build outputs are current")
    outputs.add_argument("--source-only", action="store_true",
                         help="skip the module-doc name lint, which reads build outputs")
    args = parser.parse_args(argv)
    added, modified = changed_files(root, args.base)
    modules = [rel for rel in added + modified
               if rel.startswith("CslibFrontier/") and rel.endswith(".lean")]

    def load_ileans() -> dict[str, dict]:
        lo.check_outputs(lo.DEFAULT_BUILD_DIR, args.no_build_check)
        return lo.load_ileans(lo.DEFAULT_BUILD_DIR)

    errors = check_new_tests(root, added) + check_expose_sections(root, added + modified)
    if args.source_only:
        print("Skipped the module-doc name lint (--source-only); the full check and CI run it.")
    else:
        errors += check_doc_names(root, sorted(modules), load_ileans)
    for error in errors:
        print(f"ERROR: {error}", file=sys.stderr)
    if errors:
        return 1
    scope = "source " if args.source_only else ""
    print(f"Changed-file {scope}lints passed ({len(modules)} changed library module(s), "
          f"{sum(rel.startswith(TEST_DIRS) and rel.endswith('.lean') for rel in added)} "
          "new test file(s)).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
