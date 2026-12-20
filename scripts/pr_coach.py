#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Auto-fixer and dry-run coach for recurring Lean PR review defects.

Usage:
  python3 scripts/pr_coach.py [--check | --fix] [--base REF] [--files FILE ...]
      [--whole-file] [--remove-unused-imports] [--title "feat(Area): ..."]
      [--body-file pr_body.md] [--run-preflight] [--diff] [--json | --markdown]
      [--root DIR]

Companion to `scripts/pr_preflight.py` targeting high-frequency first-round review bounces:

1. **Dead newly-added `@[local simp]` attributes (safe `--fix`):**
   Removes newly added `local simp` attributes when no non-`only` `simp` / `simpa` / `simp_all` /
   `dsimp` / `aesop` call appears after the attribute in the same file (preserving sibling
   attributes inside `@[local simp, local grind =]`).
2. **Deprecated conditional-rewrite lemmas (safe `--fix`):**
   Replaces standalone `dif_pos` -> `dite_eq_left`, `dif_neg` -> `dite_eq_right`,
   `if_pos` -> `ite_eq_left`, and `if_neg` -> `ite_eq_right` outside comments, strings,
   qualified paths (`Foo.if_pos`), and declaration names.
3. **Proof-only and unused `public import`s (flag & safe `--fix`):**
   Parses `module` headers via `scripts/ci/select_guide.py` and checks local `CslibFrontier.*`
   `public import` statements whose exported names never appear in public declaration headers,
   types, or exposed definitions (conservatively preserving `Init`, `Tactic`, `Norm`, `Simp`,
   instance/notation/macro-bearing modules, and barrel re-export files). Safe `--fix` downgrades
   proof-only `public import M` to `import M` (and removes completely unused imports only when
   `--remove-unused-imports` is passed).
4. **PR title validation (`--title`):**
   Checks `.github/workflows/pr-title.yml` conventional-title regex and synthesizes a minimal
   repaired title when invalid.
5. **`## Main results` preservation & PR body checks:**
   Verifies modified library modules do not accidentally drop or empty an existing
   `## Main results` docstring section, checks that backquoted bullet heads in `## Main results`
   still match a declared name in the file, and checks `--body-file` completeness.

Exit codes:
  0  Clean (or all findings resolved cleanly by `--fix` with zero remaining issues)
  1  Findings present in `--check` mode, or manual/advisory findings remaining after `--fix`
  2  Operational, git, or CLI usage error
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import difflib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Iterable

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
_CI_DIR = _SCRIPTS_DIR / "ci"
for _p in (str(_SCRIPTS_DIR), str(_CI_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from check_hygiene import extract_docstrings  # noqa: E402
from lean_source import masks  # noqa: E402
from select_guide import AmbiguousHeader, parse_header_details_text  # noqa: E402

SCHEMA_VERSION = 1

PR_TITLE_RE = re.compile(
    r"^(feat|fix|doc|style|refactor|test|chore|perf|ci)(\([^)]+\))?: [^ ].*[^.]$"
)
VALID_PR_TYPES = ("feat", "fix", "doc", "style", "refactor", "test", "chore", "perf", "ci")

DEPRECATED_COND_MAP: dict[str, str] = {
    "dif_pos": "dite_eq_left",
    "dif_neg": "dite_eq_right",
    "if_pos": "ite_eq_left",
    "if_neg": "ite_eq_right",
}
_DEPRECATED_COND_RE = re.compile(
    r"(?<![\w'.!?])(dif_pos|dif_neg|if_pos|if_neg)(?![\w'!?])"
)
_DECL_NAME_BEFORE_RE = re.compile(
    r"\b(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance|axiom)\s+$"
)

# Matches `@[...]` attribute blocks (single-line or short balanced brackets).
_ATTR_BLOCK_RE = re.compile(r"@\[([^\[\]]*)\]")
_LOCAL_SIMP_ENTRY_RE = re.compile(r"^local\s+simp(?:\s+only)?$")
# Matches tactics that actually consume `@[local simp]` (i.e. NOT `simp only`, `simpa only`, `dsimp only`).
_SIMP_CONSUMER_RE = re.compile(
    r"(?<![\w'.!?])(?:(?:simp|simpa|dsimp)(?!\s+only\b)|simp_all|aesop)(?![\w'!?])"
)

_HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")

_DECL_HEADER_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"((?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*)"
    r"(theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance|axiom|syntax|macro|elab|notation|infix|prefix|postfix)\b"
    r"(?:\s+(?:«([^»]+)»|([A-Za-z_][\w.'₀-₉⁰-⁹ₐ-ₜ!?]*)))?"
)
_NAMESPACE_RE = re.compile(r"^[ \t]*(?:namespace|section)\s+([A-Za-z_][\w.'₀-₉]*)\b")
_END_RE = re.compile(r"^[ \t]*end(?:\s+([A-Za-z_][\w.'₀-₉]*))?\b")
_PUBLIC_SECTION_RE = re.compile(
    r"^[ \t]*(?:@\[expose\]\s+)?public\s+section\b"
)
_EXPOSED_DECL_RE = re.compile(r"@\[[^\]]*\bexpose\b[^\]]*\]")

# Modules whose imports are side-effecting (tactics, attributes, instances, core prelude)
# and should never be downgraded or removed by a source-only import check.
_CONSERVATIVE_IMPORT_RE = re.compile(
    r"(?:^|\.)(?:Init|Tactic|Norm|Simp|Grind|Attr|Notation|Macro|Coercion|Instances?)(?:\.|$)"
)
_SIDE_EFFECT_EXPORT_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:public|scoped|local|noncomputable|meta)\s+)*"
    r"(?:instance|notation|infixl?|infixr?|prefix|postfix|macro|syntax|elab|declare_aesop_rule_sets|"
    r"register_simp_attr|register_grind_attr|scoped\s+notation|scoped\s+attribute|"
    r"attribute\s+\[|scoped\s+grind_pattern)\b",
    re.M,
)

_MAIN_RESULTS_HEADING_RE = re.compile(r"^\s*##\s+Main\s+results\s*$", re.M | re.I)
_NEXT_H2_RE = re.compile(r"^\s*##\s+", re.M)
_BULLET_HEAD_RE = re.compile(r"^\s*[-*]\s+([^\n:]+)")
_BACKTICK_IDENT_RE = re.compile(r"`([A-Za-z_][\w.'₀-₉⁰-⁹ₐ-ₜ!?]*)`")


class CoachError(RuntimeError):
    """Raised on operational, git, or usage errors (exit code 2)."""


@dataclass
class Finding:
    rule: str
    severity: str  # "fixable" | "warning" | "error"
    path: str
    line: int
    message: str
    suggestion: str = ""
    fixed: bool = False


@dataclass
class CoachReport:
    schema_version: int = SCHEMA_VERSION
    mode: str = "check"
    base: str = "origin/main"
    files_scanned: list[str] = field(default_factory=list)
    findings: list[Finding] = field(default_factory=list)
    diffs: dict[str, str] = field(default_factory=dict)
    preflight_exit: int | None = None
    preflight_summary: str = ""

    @property
    def fixed_count(self) -> int:
        return sum(1 for f in self.findings if f.fixed)

    @property
    def remaining_count(self) -> int:
        return sum(1 for f in self.findings if not f.fixed)


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            ["git", "-C", str(root), *args],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise CoachError(f"git command failed ({' '.join(args[:3])}): {exc}") from exc


def _resolve_merge_base(root: Path, base_ref: str) -> str:
    base = _git(root, "rev-parse", "--verify", "--end-of-options", f"{base_ref}^{{commit}}")
    if base.returncode != 0:
        raise CoachError(f"cannot resolve --base {base_ref!r}: {base.stderr.strip()}")
    base_sha = base.stdout.strip()
    mb = _git(root, "merge-base", base_sha, "HEAD")
    return mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base_sha


def _changed_lean_files(
    root: Path, base_sha: str
) -> tuple[list[str], set[str], dict[str, set[int]]]:
    """Return `(changed_lean_files, new_files, added_lines_by_file)` against `base_sha`."""
    ns = _git(
        root,
        "-c", "core.quotepath=false",
        "diff", "--no-color", "--no-renames", "--name-status", "-z", base_sha, "--",
    )
    if ns.returncode != 0:
        raise CoachError(f"git diff --name-status failed: {ns.stderr.strip()}")
    fields = ns.stdout.split("\0")
    changed: list[str] = []
    added_files: set[str] = set()
    for st, rel in zip(fields[0::2], fields[1::2]):
        if not rel or not rel.endswith(".lean") or st == "D":
            continue
        if (root / rel).is_file():
            changed.append(rel)
            if st == "A":
                added_files.add(rel)

    # Include untracked `.lean` files under library/tests.
    untracked = _git(
        root,
        "-c", "core.quotepath=false",
        "ls-files", "--others", "--exclude-standard", "-z", "--",
    )
    if untracked.returncode == 0:
        for rel in untracked.stdout.split("\0"):
            if rel and rel.endswith(".lean") and rel not in changed and (root / rel).is_file():
                changed.append(rel)
                added_files.add(rel)

    changed.sort()
    added_lines: dict[str, set[int]] = {}
    for rel in changed:
        if rel in added_files:
            continue
        udiff = _git(
            root,
            "-c", "core.quotepath=false",
            "diff", "--no-color", "--unified=0", base_sha, "--", rel,
        )
        if udiff.returncode != 0:
            continue
        lines_set: set[int] = set()
        cur_line = 0
        for raw_ln in udiff.stdout.splitlines():
            hm = _HUNK_RE.match(raw_ln)
            if hm:
                cur_line = int(hm.group(1))
                continue
            if raw_ln.startswith("+++") or raw_ln.startswith("---"):
                continue
            if raw_ln.startswith("+"):
                lines_set.add(cur_line)
                cur_line += 1
        added_lines[rel] = lines_set

    return changed, added_files, added_lines


def _read_git_blob(root: Path, rev: str, rel: str) -> str | None:
    proc = _git(root, "show", f"{rev}:{rel}")
    if proc.returncode != 0:
        return None
    return proc.stdout.replace("\r\n", "\n").replace("\r", "\n")


def _line_offsets(text: str) -> list[int]:
    """Return 0-based character offset of each 1-based line (`offsets[0] == 0`)."""
    offsets = [0]
    pos = 0
    while True:
        nl = text.find("\n", pos)
        if nl < 0:
            break
        offsets.append(nl + 1)
        pos = nl + 1
    return offsets


def _offset_to_line(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


# --------------------------------------------------------------------------------------------
# Rule 1: Dead newly-added `@[local simp]` attributes


def _strip_local_simp_from_attr_body(body: str) -> tuple[bool, str | None]:
    """Strip `local simp` from inside `@[...]` body.

    Returns `(changed, new_body)` where `new_body is None` means the entire `@[...]` block
    becomes empty and should be removed.
    """
    # Split top-level comma-separated entries (respecting parentheses inside attributes).
    entries: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in body:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "," and depth == 0:
            entries.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur or entries:
        entries.append("".join(cur))

    kept: list[str] = []
    changed = False
    for raw_entry in entries:
        stripped = raw_entry.strip()
        if _LOCAL_SIMP_ENTRY_RE.match(stripped):
            changed = True
            continue
        if stripped:
            kept.append(stripped)
    if not changed:
        return False, body
    if not kept:
        return True, None
    return True, ", ".join(kept)


def check_and_fix_dead_local_simp(
    rel: str,
    text: str,
    *,
    scope_lines: set[int] | None,
    apply_fix: bool,
) -> tuple[str, list[Finding]]:
    """Detect (and optionally remove) dead newly-added `@[local simp]` attributes."""
    try:
        _, syntax_masked = masks(text)
    except ValueError:
        return text, []

    # Blank `@[...]` and `attribute [...]` blocks so sibling `@[local simp]` / `@[simp]` tags
    # never spoof a downstream `simp` tactic call.
    tactic_masked = _ATTR_BLOCK_RE.sub(lambda m: " " * len(m.group(0)), syntax_masked)
    tactic_masked = re.sub(
        r"\battribute\s+\[[^\[\]]*\]",
        lambda m: " " * len(m.group(0)),
        tactic_masked,
    )

    findings: list[Finding] = []
    edits: list[tuple[int, int, str]] = []

    for match in _ATTR_BLOCK_RE.finditer(syntax_masked):
        start, end = match.span()
        line_no = _offset_to_line(text, start)
        if scope_lines is not None and line_no not in scope_lines:
            continue
        raw_body = text[start + 2 : end - 1]
        has_local_simp, new_body = _strip_local_simp_from_attr_body(raw_body)
        if not has_local_simp:
            continue

        # Check whether any non-`only` `simp`/`simpa`/`simp_all`/`dsimp`/`aesop` call appears
        # later in the file (comment-, string-, and attribute-masked).
        tail_masked = tactic_masked[end:]
        if _SIMP_CONSUMER_RE.search(tail_masked):
            continue

        if new_body is None:
            # Remove entire `@[local simp]` block cleanly (drop the whole line if nothing else on it).
            line_start = text.rfind("\n", 0, start) + 1
            line_end = text.find("\n", end)
            line_end_incl = len(text) if line_end < 0 else line_end + 1
            before_on_line = text[line_start:start]
            after_on_line = text[end : (len(text) if line_end < 0 else line_end)]
            if not before_on_line.strip() and not after_on_line.strip():
                edit_span = (line_start, line_end_incl, "")
            else:
                # Trailing horizontal space right after `@[local simp]`.
                trim_end = end
                while trim_end < len(text) and text[trim_end] in " \t":
                    trim_end += 1
                edit_span = (start, trim_end, "")
            suggestion = "Remove unused `@[local simp]` attribute"
        else:
            replacement = f"@[{new_body}]"
            edit_span = (start, end, replacement)
            suggestion = f"Replace with `{replacement}`"

        edits.append(edit_span)
        findings.append(
            Finding(
                rule="dead-local-simp",
                severity="fixable",
                path=rel,
                line=line_no,
                message=(
                    "Newly added `@[local simp]` has no downstream `simp`/`simpa`/`dsimp`/"
                    "`simp_all`/`aesop` consumer in this file (`simp only` ignores `@[local simp]`)."
                ),
                suggestion=suggestion,
                fixed=apply_fix,
            )
        )

    if not apply_fix or not edits:
        return text, findings

    updated = text
    for start, end, repl in sorted(edits, key=lambda e: e[0], reverse=True):
        updated = updated[:start] + repl + updated[end:]
    return updated, findings


# --------------------------------------------------------------------------------------------
# Rule 2: Deprecated `dif_pos` / `dif_neg` / `if_pos` / `if_neg`


def check_and_fix_deprecated_conds(
    rel: str,
    text: str,
    *,
    scope_lines: set[int] | None,
    apply_fix: bool,
) -> tuple[str, list[Finding]]:
    """Detect and replace deprecated `dif_pos`/`dif_neg`/`if_pos`/`if_neg` with Lean 4.37 names."""
    try:
        _, syntax_masked = masks(text)
    except ValueError:
        return text, []

    findings: list[Finding] = []
    edits: list[tuple[int, int, str]] = []

    for match in _DEPRECATED_COND_RE.finditer(syntax_masked):
        start, end = match.span()
        tok = match.group(1)
        line_no = _offset_to_line(text, start)
        if scope_lines is not None and line_no not in scope_lines:
            continue
        # Never rename declarations named `theorem if_pos` / `def dif_pos`.
        line_start = syntax_masked.rfind("\n", 0, start) + 1
        prefix_on_line = syntax_masked[line_start:start]
        if _DECL_NAME_BEFORE_RE.search(prefix_on_line):
            continue
        repl = DEPRECATED_COND_MAP[tok]
        edits.append((start, end, repl))
        findings.append(
            Finding(
                rule="deprecated-if-lemma",
                severity="fixable",
                path=rel,
                line=line_no,
                message=f"Deprecated conditional rewrite `{tok}` used; prefer `{repl}`.",
                suggestion=f"Replace `{tok}` with `{repl}`",
                fixed=apply_fix,
            )
        )

    if not apply_fix or not edits:
        return text, findings

    updated = text
    for start, end, repl in sorted(edits, key=lambda e: e[0], reverse=True):
        updated = updated[:start] + repl + updated[end:]
    return updated, findings


# --------------------------------------------------------------------------------------------
# Rule 3: Proof-only / unused `public import`s


def _scan_exported_symbols(mod_path: Path) -> tuple[set[str], set[str], bool]:
    """Return `(exported_tails, namespaces, has_side_effects)` for a local Lean module."""
    try:
        text = mod_path.read_text(encoding="utf-8", errors="replace")
        _, syntax_masked = masks(text)
    except (OSError, ValueError):
        return set(), set(), True

    # Conservative guard: modules exporting instances, notations, macros, or simp/grind attrs
    # can be load-bearing in public signatures without explicit name mentions.
    if _SIDE_EFFECT_EXPORT_RE.search(syntax_masked):
        return set(), set(), True

    tails: set[str] = set()
    namespaces: set[str] = set()
    for line in syntax_masked.splitlines():
        nm = _NAMESPACE_RE.match(line)
        if nm:
            ns = nm.group(1)
            for part in ns.split("."):
                if len(part) >= 2:
                    namespaces.add(part)
            continue
        dm = _DECL_HEADER_RE.match(line)
        if not dm:
            continue
        mods, kind, qname, name = dm.groups()
        if "private" in (mods or ""):
            continue
        if kind in {"instance", "syntax", "macro", "elab", "notation", "infix", "prefix", "postfix"}:
            return set(), set(), True
        decl = qname or name
        if decl:
            tail = decl.rsplit(".", 1)[-1]
            if tail:
                tails.add(tail)
    return tails, namespaces, False


def _split_public_and_proof_surfaces(syntax_masked: str, header_end: int) -> tuple[str, str, bool]:
    """Split a masked Lean module body into `(public_signature_text, proof_and_private_text, has_decls)`.

    Conservative: when in doubt (e.g., `@[expose]` section or `structure`/`class`/`inductive`/
    `abbrev`/`def` body inside `@[expose] public section`), keeps text in the public surface
    so we never falsely downgrade a load-bearing `public import`.
    """
    body = syntax_masked[header_end:]
    lines = body.splitlines(keepends=True)
    pub_parts: list[str] = []
    priv_parts: list[str] = []
    in_exposed_section = False
    in_public_section = False
    cur_mode = "public"  # "public" | "proof" | "private"
    has_decls = False

    for ln in lines:
        stripped = ln.strip()
        if not stripped:
            continue
        if _PUBLIC_SECTION_RE.match(ln):
            in_public_section = True
            in_exposed_section = "@[expose]" in ln
            pub_parts.append(ln)
            continue
        if re.match(r"^[ \t]*end\b", ln):
            in_exposed_section = False
            in_public_section = False
            cur_mode = "public"
            pub_parts.append(ln)
            continue

        dm = _DECL_HEADER_RE.match(ln)
        if dm:
            has_decls = True
            mods, kind = dm.group(1) or "", dm.group(2)
            is_priv = "private" in mods
            is_pub = ("public" in mods or in_public_section) and not is_priv
            is_exposed_def = (
                is_pub
                and kind in {"def", "abbrev"}
                and (in_exposed_section or bool(_EXPOSED_DECL_RE.search(ln)))
            )
            if is_priv:
                cur_mode = "private"
                priv_parts.append(ln)
                continue
            if kind in {"structure", "class", "inductive"} or is_exposed_def:
                cur_mode = "public"
                pub_parts.append(ln)
                continue
            # Theorem/lemma or non-exposed def: header up to `:=` is public; proof after `:=` is private.
            assign = ln.find(":=")
            if assign >= 0:
                pub_parts.append(ln[:assign] + "\n")
                priv_parts.append(ln[assign:])
                cur_mode = "proof"
            else:
                pub_parts.append(ln)
                cur_mode = "sig"
            continue

        if cur_mode == "sig":
            assign = ln.find(":=")
            if assign >= 0:
                pub_parts.append(ln[:assign] + "\n")
                priv_parts.append(ln[assign:])
                cur_mode = "proof"
            else:
                pub_parts.append(ln)
        elif cur_mode in {"proof", "private"}:
            priv_parts.append(ln)
        else:
            pub_parts.append(ln)

    return "".join(pub_parts), "".join(priv_parts), has_decls


def _ident_tokens(masked_text: str) -> set[str]:
    return set(re.findall(r"[A-Za-z_][\w'₀-₉⁰-⁹ₐ-ₜ!?]*", masked_text))


def check_and_fix_public_imports(
    root: Path,
    rel: str,
    text: str,
    *,
    apply_fix: bool,
    remove_unused_imports: bool = False,
) -> tuple[str, list[Finding]]:
    """Detect proof-only or unused `public import`s in `module` files and safely downgrade/remove."""
    if rel in {"CslibFrontier.lean", "CslibFrontierTests.lean", "CslibFrontierResults.lean"}:
        return text, []
    try:
        has_module_kw, _ = parse_header_details_text(text)
    except AmbiguousHeader:
        return text, []
    if not has_module_kw:
        return text, []

    try:
        _, syntax_masked = masks(text)
    except ValueError:
        return text, []

    # Locate the end of the import header cleanly.
    import_line_re = re.compile(
        r"^(?P<lead>[ \t]*)(?P<pub>public[ \t]+)?(?:(?P<meta>meta[ \t]+))?import[ \t]+(?:all[ \t]+)?(?P<mod>[A-Za-z_][\w.']+)[ \t]*(?:--.*)?$",
        re.M,
    )
    import_matches = list(import_line_re.finditer(syntax_masked))
    if not import_matches:
        return text, []
    header_end = import_matches[-1].end()

    pub_surface, priv_surface, has_decls = _split_public_and_proof_surfaces(
        syntax_masked, header_end
    )
    if not has_decls:
        # Pure barrel / re-export module — every `public import` is intentional.
        return text, []

    pub_tokens = _ident_tokens(pub_surface)
    priv_tokens = _ident_tokens(priv_surface)

    findings: list[Finding] = []
    edits: list[tuple[int, int, str]] = []

    for m in import_matches:
        if not m.group("pub") or m.group("meta"):
            continue
        mod = m.group("mod")
        if not mod.startswith("CslibFrontier."):
            continue
        if _CONSERVATIVE_IMPORT_RE.search(mod):
            continue
        mod_file = root / (mod.replace(".", "/") + ".lean")
        if not mod_file.is_file():
            continue
        tails, namespaces, has_side_effects = _scan_exported_symbols(mod_file)
        if has_side_effects or not tails:
            continue
        # If the module's last path component or any exported declaration/namespace appears in the
        # public surface, keep `public import` untouched.
        mod_leaf = mod.rsplit(".", 1)[-1]
        symbols = tails | namespaces | {mod_leaf}
        if pub_tokens & symbols:
            continue

        line_no = _offset_to_line(text, m.start())
        used_in_proof = bool(priv_tokens & symbols)
        line_start = text.rfind("\n", 0, m.start()) + 1
        line_end = text.find("\n", m.end())
        line_end_incl = len(text) if line_end < 0 else line_end + 1
        orig_line = text[line_start:line_end_incl]

        if used_in_proof:
            new_line = re.sub(r"^([ \t]*)public[ \t]+import\b", r"\1import", orig_line, count=1)
            edits.append((line_start, line_end_incl, new_line))
            findings.append(
                Finding(
                    rule="proof-only-public-import",
                    severity="fixable",
                    path=rel,
                    line=line_no,
                    message=(
                        f"`public import {mod}` is used only in proof/private bodies, "
                        "not in public signatures."
                    ),
                    suggestion=f"Downgrade to `import {mod}`",
                    fixed=apply_fix,
                )
            )
        else:
            if remove_unused_imports:
                edits.append((line_start, line_end_incl, ""))
                suggestion = f"Remove unused `public import {mod}`"
                fixed_flag = apply_fix
            else:
                new_line = re.sub(r"^([ \t]*)public[ \t]+import\b", r"\1import", orig_line, count=1)
                edits.append((line_start, line_end_incl, new_line))
                suggestion = (
                    f"Downgrade to `import {mod}` (or pass `--remove-unused-imports` to delete)"
                )
                fixed_flag = apply_fix
            findings.append(
                Finding(
                    rule="unused-public-import",
                    severity="fixable",
                    path=rel,
                    line=line_no,
                    message=(
                        f"`public import {mod}` has no referenced declarations in this file "
                        "(neither public signatures nor proof bodies)."
                    ),
                    suggestion=suggestion,
                    fixed=fixed_flag,
                )
            )

    if not apply_fix or not edits:
        return text, findings

    updated = text
    for start, end, repl in sorted(edits, key=lambda e: e[0], reverse=True):
        updated = updated[:start] + repl + updated[end:]
    return updated, findings


# --------------------------------------------------------------------------------------------
# Rule 4: PR title regex check & repair suggestion


def suggest_pr_title_fix(title: str) -> str:
    """Synthesize a minimal valid conventional PR title matching `.github/workflows/pr-title.yml`."""
    cleaned = " ".join(title.strip().split())
    cleaned = cleaned.rstrip(". ")
    if not cleaned:
        return "chore(scope): describe change"

    m = re.match(r"^([A-Za-z]+)(\([^)]*\))?\s*:\s*(.*)$", cleaned)
    if m:
        kind = m.group(1).lower()
        scope = m.group(2) or ""
        desc = m.group(3).strip().rstrip(". ")
        alias = {
            "docs": "doc",
            "feature": "feat",
            "bugfix": "fix",
            "tests": "test",
            "cleanup": "refactor",
            "build": "chore",
        }
        kind = alias.get(kind, kind)
        if kind not in VALID_PR_TYPES:
            kind = "feat"
        if scope == "()":
            scope = ""
        if not desc:
            desc = "update implementation"
        return f"{kind}{scope}: {desc}"

    return f"feat: {cleaned}"


def check_pr_title(title: str | None) -> list[Finding]:
    """Validate `--title` against `.github/workflows/pr-title.yml`."""
    if title is None:
        return []
    if PR_TITLE_RE.match(title):
        return []
    reasons: list[str] = []
    if title.endswith("."):
        reasons.append("trailing period is disallowed")
    if ":" not in title:
        reasons.append("missing `<type>(<scope>): <summary>` prefix")
    elif not re.match(r"^(?:feat|fix|doc|style|refactor|test|chore|perf|ci)(?:\([^)]+\))?:", title):
        reasons.append(f"prefix must start with one of {', '.join(VALID_PR_TYPES)}")
    elif re.search(r":(?:[^ ]|  )", title):
        reasons.append("use exactly one space after `:`")
    reason_str = "; ".join(reasons) if reasons else "does not match pr-title.yml regex"
    suggested = suggest_pr_title_fix(title)
    return [
        Finding(
            rule="pr-title-format",
            severity="error",
            path="<PR title>",
            line=1,
            message=f"PR title {title!r} fails `pr-title.yml` check ({reason_str}).",
            suggestion=f"Use `{suggested}`",
            fixed=False,
        )
    ]


# --------------------------------------------------------------------------------------------
# Rule 5: `## Main results` preservation & PR body checks


def _extract_main_results_bullets(text: str) -> tuple[bool, list[tuple[int, str]]]:
    """Extract `(has_section, [(line_1based, ident), ...])` from a module's `/-! ... -/` docstring."""
    docs = extract_docstrings(text)
    for start, raw_doc in docs:
        if start < 3 or not text.startswith("/-!", start - 3):
            continue
        hm = _MAIN_RESULTS_HEADING_RE.search(raw_doc)
        if not hm:
            continue
        after = raw_doc[hm.end() :]
        nxt = _NEXT_H2_RE.search(after)
        section = after[: nxt.start()] if nxt else after
        base_line = _offset_to_line(text, start + hm.end())
        idents: list[tuple[int, str]] = []
        for idx, line in enumerate(section.splitlines()):
            bm = _BULLET_HEAD_RE.match(line)
            if not bm:
                continue
            head = bm.group(1)
            for im in _BACKTICK_IDENT_RE.finditer(head):
                idents.append((base_line + idx, im.group(1)))
        return True, idents
    return False, []


def _declared_names_in_file(text: str) -> set[str]:
    """Collect declared full and tail names in a Lean source file."""
    try:
        _, syntax_masked = masks(text)
    except ValueError:
        return set()
    names: set[str] = set()
    ns_stack: list[str] = []
    for line in syntax_masked.splitlines():
        nm = _NAMESPACE_RE.match(line)
        if nm:
            ns_stack.append(nm.group(1))
            continue
        em = _END_RE.match(line)
        if em and ns_stack:
            ns_stack.pop()
            continue
        dm = _DECL_HEADER_RE.match(line)
        if not dm:
            continue
        decl = dm.group(3) or dm.group(4)
        if not decl:
            continue
        names.add(decl)
        names.add(decl.rsplit(".", 1)[-1])
        if ns_stack:
            full = ".".join([*ns_stack, decl])
            names.add(full)
    return names


def check_main_results_preservation(
    root: Path,
    rel: str,
    text: str,
    *,
    base_sha: str | None,
) -> list[Finding]:
    """Ensure modified library files preserve `## Main results` and keep bullet heads valid."""
    if not rel.startswith("CslibFrontier/"):
        return []
    findings: list[Finding] = []
    cur_has, cur_idents = _extract_main_results_bullets(text)

    if base_sha is not None:
        old_text = _read_git_blob(root, base_sha, rel)
        if old_text is not None:
            old_has, old_idents = _extract_main_results_bullets(old_text)
            if old_has and not cur_has:
                findings.append(
                    Finding(
                        rule="main-results-dropped",
                        severity="error",
                        path=rel,
                        line=1,
                        message=(
                            "Existing `## Main results` module docstring section was removed "
                            "compared to base."
                        ),
                        suggestion="Restore the `## Main results` section listing key public theorems.",
                    )
                )
            elif old_has and old_idents and not cur_idents:
                findings.append(
                    Finding(
                        rule="main-results-emptied",
                        severity="warning",
                        path=rel,
                        line=1,
                        message="Existing `## Main results` section now lists zero backquoted declarations.",
                        suggestion="Keep the key public declarations documented under `## Main results`.",
                    )
                )

    if cur_has and cur_idents:
        declared = _declared_names_in_file(text)
        for line_no, ident in cur_idents:
            tail = ident.rsplit(".", 1)[-1]
            if ident not in declared and tail not in declared:
                findings.append(
                    Finding(
                        rule="main-results-missing-decl",
                        severity="warning",
                        path=rel,
                        line=line_no,
                        message=(
                            f"`## Main results` bullet references `{ident}`, which is not declared "
                            "in this module."
                        ),
                        suggestion=(
                            f"Update or remove `{ident}` in `## Main results` so it matches a "
                            "declared theorem/definition."
                        ),
                    )
                )
    return findings


def check_pr_body(body_text: str | None, *, touches_library: bool) -> list[Finding]:
    """Check PR description for required sections (`## AI assistance`, validation, main results)."""
    if body_text is None:
        return []
    findings: list[Finding] = []
    if not re.search(r"(?m)^##\s+AI assistance\b", body_text):
        findings.append(
            Finding(
                rule="pr-body-ai-assistance",
                severity="warning",
                path="<PR body>",
                line=1,
                message="PR body is missing a `## AI assistance` section.",
                suggestion="Add `## AI assistance` describing any tools/models used (or `None`).",
            )
        )
    if touches_library and not re.search(
        r"(?mi)^(?:##\s+(?:Main results|Summary|Validation)|Quality pass:)", body_text
    ):
        findings.append(
            Finding(
                rule="pr-body-summary",
                severity="warning",
                path="<PR body>",
                line=1,
                message="Library PR body is missing a `## Main results` / `## Summary` or `Quality pass:` block.",
                suggestion="Add `## Main results` and `## Validation` sections summarizing proved theorems and checks run.",
            )
        )
    return findings


# --------------------------------------------------------------------------------------------
# Orchestration & CLI


def coach_files(
    root: Path,
    files: Iterable[str],
    *,
    base_sha: str | None = None,
    new_files: set[str] | None = None,
    added_lines: dict[str, set[int]] | None = None,
    apply_fix: bool = False,
    whole_file: bool = False,
    remove_unused_imports: bool = False,
    title: str | None = None,
    body_text: str | None = None,
    base_label: str = "origin/main",
) -> CoachReport:
    """Run all coach checks (and safe fixes when `apply_fix=True`) on `files`."""
    file_list = sorted(dict.fromkeys(files))
    new_files = new_files or set()
    added_lines = added_lines or {}
    report = CoachReport(
        mode="fix" if apply_fix else "check",
        base=base_label,
        files_scanned=file_list,
    )

    report.findings.extend(check_pr_title(title))
    touches_library = any(f.startswith("CslibFrontier/") for f in file_list)
    report.findings.extend(check_pr_body(body_text, touches_library=touches_library))

    for rel in file_list:
        path = root / rel
        if not path.is_file():
            continue
        orig = path.read_text(encoding="utf-8", errors="replace").replace("\r\n", "\n")
        cur = orig

        if whole_file or rel in new_files or rel not in added_lines:
            scope_lines: set[int] | None = None
        else:
            scope_lines = added_lines[rel]

        # Run line-count-preserving deprecated conditional rewrite first so diff-hunk
        # line numbers stay exact for dead `@[local simp]` detection below.
        cur, f_cond = check_and_fix_deprecated_conds(
            rel, cur, scope_lines=scope_lines, apply_fix=apply_fix
        )
        report.findings.extend(f_cond)

        cur, f_simp = check_and_fix_dead_local_simp(
            rel, cur, scope_lines=scope_lines, apply_fix=apply_fix
        )
        report.findings.extend(f_simp)

        cur, f_imp = check_and_fix_public_imports(
            root,
            rel,
            cur,
            apply_fix=apply_fix,
            remove_unused_imports=remove_unused_imports,
        )
        report.findings.extend(f_imp)

        report.findings.extend(
            check_main_results_preservation(root, rel, cur, base_sha=base_sha)
        )

        # Generate unified diff preview (even in `--check` mode by computing dry-run preview!).
        preview_text = cur
        if not apply_fix and any(f.severity == "fixable" and f.path == rel for f in report.findings):
            sim = orig
            sim, _ = check_and_fix_deprecated_conds(
                rel, sim, scope_lines=scope_lines, apply_fix=True
            )
            sim, _ = check_and_fix_dead_local_simp(
                rel, sim, scope_lines=scope_lines, apply_fix=True
            )
            sim, _ = check_and_fix_public_imports(
                root,
                rel,
                sim,
                apply_fix=True,
                remove_unused_imports=remove_unused_imports,
            )
            preview_text = sim

        if preview_text != orig:
            diff_str = "".join(
                difflib.unified_diff(
                    orig.splitlines(keepends=True),
                    preview_text.splitlines(keepends=True),
                    fromfile=f"a/{rel}",
                    tofile=f"b/{rel}",
                )
            )
            if diff_str:
                report.diffs[rel] = diff_str

        if apply_fix and cur != orig:
            path.write_text(cur, encoding="utf-8")

    return report


def run_preflight_companion(
    root: Path,
    *,
    base: str,
    title: str | None,
    body_file: Path | None,
) -> tuple[int, str]:
    """Invoke sibling `scripts/pr_preflight.py` when requested via `--run-preflight`."""
    script = root / "scripts/pr_preflight.py"
    if not script.is_file():
        return 2, "scripts/pr_preflight.py not found"
    cmd = [sys.executable, "-B", str(script), "--root", str(root), "--base", base]
    if title is not None:
        cmd.extend(["--title", title])
    if body_file is not None:
        cmd.extend(["--body-file", str(body_file)])
    proc = subprocess.run(
        cmd,
        capture_output=True,
        stdin=subprocess.DEVNULL,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=180,
    )
    out = (proc.stdout or proc.stderr or "").strip()
    return proc.returncode, out


def render_markdown(report: CoachReport, *, show_diff: bool = False) -> str:
    lines = [
        f"## PR Coach ({report.mode})",
        "",
        f"- **Base:** `{report.base}`",
        f"- **Lean files scanned:** {len(report.files_scanned)}",
        f"- **Findings:** {len(report.findings)} total "
        f"({report.fixed_count} fixed, {report.remaining_count} remaining)",
        "",
    ]
    if report.findings:
        lines.append("| Rule | Status | Location | Detail | Minimal fix |")
        lines.append("|---|---|---|---|---|")
        for f in report.findings:
            status = "FIXED" if f.fixed else f.severity.upper()
            loc = f"`{f.path}:{f.line}`" if f.path != "<PR title>" and f.path != "<PR body>" else f"`{f.path}`"
            lines.append(
                f"| `{f.rule}` | {status} | {loc} | {f.message} | {f.suggestion} |"
            )
        lines.append("")
    else:
        lines.append("No coach defects found.")
        lines.append("")

    if show_diff and report.diffs:
        lines.append("### Proposed / applied diff")
        lines.append("")
        for rel, diff_str in sorted(report.diffs.items()):
            lines.append(f"```diff\n{diff_str.rstrip()}\n```")
            lines.append("")

    if report.preflight_exit is not None:
        lines.append(f"### Companion `pr_preflight.py` (exit {report.preflight_exit})")
        lines.append("")
        if report.preflight_summary:
            lines.append(report.preflight_summary)
            lines.append("")

    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description=__doc__.splitlines()[0],
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="dry-run check mode without modifying files (default)",
    )
    mode.add_argument(
        "--fix",
        action="store_true",
        help="apply safe deterministic rewrites in-place",
    )
    ap.add_argument(
        "--base",
        default="origin/main",
        help="git base ref for diff discovery (default: origin/main)",
    )
    ap.add_argument(
        "--files",
        nargs="+",
        default=None,
        help="explicit Lean file paths (relative to --root) instead of git diff discovery",
    )
    ap.add_argument(
        "--whole-file",
        action="store_true",
        help="check whole changed files rather than restricting line-level rules to added diff hunks",
    )
    ap.add_argument(
        "--remove-unused-imports",
        action="store_true",
        help="with --fix, delete completely unused local `public import` lines instead of downgrading",
    )
    ap.add_argument("--title", default=None, help="PR title to validate against pr-title.yml")
    ap.add_argument("--body-file", type=Path, default=None, help="PR description file to validate")
    ap.add_argument(
        "--run-preflight",
        action="store_true",
        help="also invoke scripts/pr_preflight.py after coach checks/fixes",
    )
    ap.add_argument("--diff", action="store_true", help="include unified diff preview in output")
    fmt = ap.add_mutually_exclusive_group()
    fmt.add_argument("--markdown", action="store_true", help="Markdown output (default)")
    fmt.add_argument("--json", action="store_true", help="JSON output")
    ap.add_argument("--root", type=Path, default=ROOT, help="repository root directory")
    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)
    root = args.root.resolve()
    apply_fix = bool(args.fix)

    try:
        body_text: str | None = None
        if args.body_file is not None:
            try:
                body_text = args.body_file.read_text(encoding="utf-8")
            except OSError as exc:
                raise CoachError(f"cannot read --body-file {args.body_file}: {exc}") from exc

        base_sha: str | None = None
        new_files: set[str] = set()
        added_lines: dict[str, set[int]] = {}
        if args.files is not None:
            files = []
            for raw in args.files:
                p = Path(raw)
                rel = p.resolve().relative_to(root).as_posix() if p.is_absolute() else p.as_posix()
                files.append(rel)
            whole_file = True
        else:
            base_sha = _resolve_merge_base(root, args.base)
            files, new_files, added_lines = _changed_lean_files(root, base_sha)
            whole_file = bool(args.whole_file)

        report = coach_files(
            root,
            files,
            base_sha=base_sha,
            new_files=new_files,
            added_lines=added_lines,
            apply_fix=apply_fix,
            whole_file=whole_file,
            remove_unused_imports=args.remove_unused_imports,
            title=args.title,
            body_text=body_text,
            base_label=args.base,
        )

        if args.run_preflight:
            pf_rc, pf_out = run_preflight_companion(
                root, base=args.base, title=args.title, body_file=args.body_file
            )
            report.preflight_exit = pf_rc
            report.preflight_summary = pf_out

        if args.json:
            payload = {
                "schema_version": report.schema_version,
                "mode": report.mode,
                "base": report.base,
                "files_scanned": report.files_scanned,
                "fixed_count": report.fixed_count,
                "remaining_count": report.remaining_count,
                "findings": [asdict(f) for f in report.findings],
                "diffs": report.diffs if args.diff else {},
                "preflight_exit": report.preflight_exit,
            }
            sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
        else:
            sys.stdout.write(render_markdown(report, show_diff=args.diff))

        if report.remaining_count > 0:
            return 1
        if report.preflight_exit is not None and report.preflight_exit != 0:
            return 1
        return 0
    except CoachError as exc:
        print(f"pr_coach: error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
