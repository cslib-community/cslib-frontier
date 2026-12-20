#!/usr/bin/env python3
"""Static source-level soundness audit & Lean 4 `#print axioms` generator for `build.py` (stdlib only).

Audits every Complexity Zoo edge extracted by `tools/class_inclusions/build.py` directly against
`CslibFrontier/**/*.lean` (either from a working tree or read-only via `--git-rev`):
  1. Auto-scanned `A_(subset|ssubset|eq|not_subset)_B` theorems in `ALLOWED_PARENTS`:
     - Public `theorem`/`lemma` (excluding `axiom` declarations via `DECL_START_RE`), zero
       `sorry`/`admit`/`native_decide`.
     - Balanced-delimiter top-level binder check across `(...)`, `{...}`, `⦃...⦄`, `[...]`
       (plus enclosing `variable` declarations): rejects conditional proposition hypotheses and
       top-level implications (`→` or `->`).
     - Top-level return type matches the claimed relation (`⊆`, `⊂`/`SSubset`, `=`, `¬ ... ⊆ ...`)
       and rejects negated statements for positive relations.
  2. All required `EXTRA`, `COMPOUND_EXTRA`, `CO_CLOSED_THEOREMS`, `COMPLEMENT_THEOREMS`,
     `CAPTURES`, and `FRONTIER_HIGHLIGHTS` declarations — plus every active optional entry in
     `CO_CLOSED_THEOREMS`, `OPTIONAL_CAPTURES`, and `OPTIONAL_EXTRA` present in `CslibFrontier/`:
     - Present as exact fully-qualified public theorems, zero `sorry`/`admit`/`native_decide`.
  3. `--emit-lean <path>` emits a valid Lean 4 file (`import` lines first, then module docstring
     and `#print axioms` commands) covering every active Zoo theorem.
"""
from __future__ import annotations

import argparse
import io
import json
import re
import subprocess
import sys
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import build as ci  # noqa: E402

# Untyped implicit parameter names legitimately appearing in polymorphic complexity-class theorems.
ALLOWED_UNTYPED_NAMES = frozenset({
    "enc", "input", "α", "β", "γ", "σ", "τ", "Input", "F", "K", "R",
    "k", "n", "m", "p", "q", "d",
})
PROP_TYPE_TOKEN_RE = re.compile(r"(?:→|->|↔|=|≠|⊆|⊂|∈|∉|¬|∀|∃|<|>|≤|≥|∧|∨|\bProp\b|\bNot\b|\bFact\b)")
NON_DATA_PROP_RE = re.compile(r"(?:↔|=|≠|⊆|⊂|∈|∉|¬|∀|∃|<|>|≤|≥|∧|∨|\bNot\b|\bTrue\b|\bFalse\b|\bFact\b)")
TYPE_SORT_RE = re.compile(r"^(?:Type|Sort)(?:\*|\s+[A-Za-z0-9_']+)?$")
ENCODING_TYPE_RE = re.compile(r"^[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'α-ωΑ-Ω]*\s*↪\s*List\s+Bool$")
DIRECT_DATA_TYPES = frozenset({"ℕ", "Nat", "ℕ → ℕ", "Nat → Nat", "ℕ -> ℕ", "Nat -> Nat"})
DATA_ATOM_RE = re.compile(
    r"^(?:ℕ|Nat|Bool|Unit|List\s+Bool|Polynomial\s+ℕ|List\s+\(Polynomial\s+ℕ\)|"
    r"Set\s+(?:[αβγ]|\(List\s+Bool\))|Language\s+Bool|PromiseProblem\s+[αβγ]|"
    r"Fin\s+[A-Za-z0-9_']+|[αβγστ]|F|K|R)$"
)
BYPASS_RE = re.compile(r"\b(?:sorry|admit|native_decide)\b")
DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*((?:(?:public|private|protected|noncomputable)\s+)*)(theorem|lemma)\s+([^\s:({\[]+)"
)
SCOPE_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(namespace|(?:(?:public|noncomputable)\s+)*section|mutual|end)\b\s*([^\s]*)"
)

# Source subtrees owning Complexity Zoo declarations (matches `test_build.py`).
ZOO_ROOTS = (
    "CslibFrontier/Computability/Complexity",
    "CslibFrontier/Computability/Circuit",
    "CslibFrontier/Computability/PCP",
    "CslibFrontier/Computability/WordRAM",
    "CslibFrontier/Logics",
)


def strip_comments(text: str) -> str:
    """Remove Lean block comments `/- ... -/` and `--` line comments while preserving line numbers."""
    out = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in out.splitlines())


def iter_lean_sources(repo: Path, git_rev: str | None) -> list[tuple[str, str]]:
    """Return `(rel_path, source_text)` for all `.lean` files under the Complexity Zoo roots."""
    if git_rev:
        tar_bytes = subprocess.check_output(
            ["git", "-C", str(repo), "archive", "--format=tar", git_rev, *ZOO_ROOTS],
        )
        out: list[tuple[str, str]] = []
        with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:") as tf:
            for member in tf.getmembers():
                if member.isfile() and member.name.endswith(".lean"):
                    fobj = tf.extractfile(member)
                    if fobj is not None:
                        out.append((member.name, fobj.read().decode("utf-8", errors="replace")))
        return sorted(out)
    out = []
    for root in ZOO_ROOTS:
        base = repo / root
        if base.is_dir():
            for p in sorted(base.rglob("*.lean")):
                out.append((str(p.relative_to(repo)), p.read_text(encoding="utf-8")))
    return out


def extract_top_level_binders(text: str) -> list[tuple[str, str]]:
    """Extract top-level `(delim, inner)` binders across `(...)`, `{...}`, `⦃...⦄`, and `[...]`."""
    pairs = {"(": ")", "{": "}", "⦃": "⦄", "[": "]"}
    closers = set(pairs.values())
    out: list[tuple[str, str]] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in pairs:
            open_ch = ch
            stack = [pairs[ch]]
            start = i + 1
            j = i + 1
            while j < n and stack:
                c = text[j]
                if c in pairs:
                    stack.append(pairs[c])
                elif c in closers and stack and c == stack[-1]:
                    stack.pop()
                j += 1
            if not stack:
                out.append((open_ch, text[start:j - 1].strip()))
                i = j
                continue
        i += 1
    return out


def _split_top_level_colon(inner: str) -> tuple[str, str] | None:
    """Split a binder body `names : type` at its first depth-0 `:`, returning `None` if absent."""
    depth = 0
    for idx, ch in enumerate(inner):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            return inner[:idx].strip(), inner[idx + 1:].strip()
    return None


def _has_top_level_prop_token(expr: str) -> bool:
    """Return True if `expr` contains a proposition/implication/relation operator at depth 0."""
    # Check both depth-0 operators and any top-level arrow inside a binder type.
    depth = 0
    top_chars: list[str] = []
    for ch in expr:
        if ch in "([{⦃":
            depth += 1
            top_chars.append(" ")
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
            top_chars.append(" ")
        elif depth == 0:
            top_chars.append(ch)
    top_text = "".join(top_chars)
    return bool(PROP_TYPE_TOKEN_RE.search(top_text))


def _split_top_level_arrows(expr: str) -> list[str]:
    """Split `expr` on depth-0 `→` or `->` arrows."""
    parts: list[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "→":
                parts.append(expr[start:i].strip())
                start = i + 1
            elif ch == "-" and i + 1 < n and expr[i + 1] == ">":
                parts.append(expr[start:i].strip())
                i += 1
                start = i + 1
        i += 1
    parts.append(expr[start:].strip())
    return parts


def _is_data_product(expr: str) -> bool:
    """Return True if `expr` is a product (`×`) of basic non-Prop data atoms."""
    s = " ".join(_strip_outer_parens(expr).split())
    factors: list[str] = []
    depth = 0
    start = 0
    for idx, ch in enumerate(s):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif ch == "×" and depth == 0:
            factors.append(s[start:idx].strip())
            start = idx + 1
    factors.append(s[start:].strip())
    return bool(factors) and all(bool(DATA_ATOM_RE.match(" ".join(_strip_outer_parens(f).split()))) for f in factors)


def _is_benign_binder_type(type_str: str, allow_relation: bool = False) -> bool:
    """Return True if `type_str` is manifestly a non-hypothesis type/encoding/data parameter type."""
    s = " ".join(_strip_outer_parens(type_str).split())
    if not s:
        return False
    if TYPE_SORT_RE.match(s) or ENCODING_TYPE_RE.match(s):
        return True
    if s in DIRECT_DATA_TYPES:
        return True
    if not allow_relation:
        return False
    if NON_DATA_PROP_RE.search(s):
        return False
    parts = _split_top_level_arrows(s)
    if len(parts) == 1:
        return _is_data_product(parts[0])
    # A function/predicate variable (`α → List Bool → Prop`, `α × List Bool → Bool`, etc.)
    # built strictly from basic data atoms; bare `Prop` without arguments is rejected above.
    return all(_is_data_product(p) for p in parts[:-1]) and (
        _is_data_product(parts[-1]) or _strip_outer_parens(parts[-1]) == "Prop"
    )


def conditional_binders(binders: str, *, allow_relation: bool = False) -> list[str]:
    """Return any top-level `(...)`, `{...}`, `⦃...⦄`, or `[...]` binder that may be a hypothesis."""
    bad: list[str] = []
    close_map = {"(": ")", "{": "}", "⦃": "⦄", "[": "]"}
    for delim, inner in extract_top_level_binders(binders):
        if delim == "[":
            # Typeclass instances (e.g. `[Field F]`, `[L.IsRelational]`) are allowed unless
            # they smuggle an arrow/equality/Fact proposition.
            if _has_top_level_prop_token(inner):
                bad.append(f"{delim}{inner}{close_map[delim]}")
            continue
        split = _split_top_level_colon(inner)
        if split is None:
            names = [tok for tok in inner.split() if tok]
            if delim not in ("{", "⦃") or not names or any(nm not in ALLOWED_UNTYPED_NAMES for nm in names):
                bad.append(f"{delim}{inner}{close_map[delim]}")
            continue
        names_str, type_str = split
        names = [tok for tok in names_str.split() if tok]
        if not names or not _is_benign_binder_type(type_str, allow_relation=allow_relation):
            bad.append(f"{delim}{inner}{close_map[delim]}")
    return bad


def parse_public_theorems(rel_path: str, raw_text: str) -> dict[str, dict]:
    """Extract `{full_name: {file, line, signature, body, scope_variables}}` for public theorems."""
    clean = strip_comments(raw_text)
    lines = clean.splitlines()
    scopes: list[list[str]] = []
    var_stack: list[list[str]] = [[]]
    theorems: dict[str, dict] = {}
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i].strip()
        m_scope = SCOPE_START_RE.match(line)
        if m_scope:
            kw, arg = m_scope.groups()
            if kw == "namespace":
                scopes.append(arg.split(".") if arg else [])
                var_stack.append([])
            elif kw == "end":
                if scopes:
                    scopes.pop()
                if len(var_stack) > 1:
                    var_stack.pop()
            else:
                scopes.append([])
                var_stack.append([])
            i += 1
            continue
        if re.match(r"^variable\b", line):
            var_parts = [line]
            j = i + 1
            while j < n and lines[j] and lines[j][0].isspace():
                var_parts.append(lines[j].strip())
                j += 1
            var_text = " ".join(var_parts)
            var_stack[-1].extend(conditional_binders(var_text, allow_relation=True))
            i = j
            continue
        m_decl = DECL_START_RE.match(line)
        if m_decl:
            vis, _, name = m_decl.groups()
            start_i = i
            sig_parts = [line]
            has_assign = ":=" in line or line.endswith("where")
            j = i + 1
            while j < n:
                nxt = lines[j]
                if nxt and not nxt[0].isspace():
                    if re.match(
                        r"^(?:@\[|namespace\b|end\b|section\b|noncomputable\b|public\b|private\b|"
                        r"protected\b|theorem\b|lemma\b|def\b|abbrev\b|structure\b|inductive\b|"
                        r"class\b|instance\b|variable\b|open\b|attribute\b|set_option\b|#)",
                        nxt,
                    ):
                        break
                if not has_assign:
                    sig_parts.append(nxt.strip())
                    if ":=" in nxt or nxt.strip().endswith("where"):
                        has_assign = True
                j += 1
            if "private" not in (vis or "").split():
                if name.startswith("_root_."):
                    full = name.removeprefix("_root_.")
                else:
                    prefix = [p for s in scopes for p in s]
                    full = ".".join(prefix + [name])
                sig = " ".join(sig_parts).split(":=", 1)[0].strip()
                body = "\n".join(lines[start_i:j])
                active_vars = [v for frame in var_stack for v in frame]
                theorems[full] = {
                    "file": rel_path,
                    "line": start_i + 1,
                    "signature": sig,
                    "body": body,
                    "scope_variables": active_vars,
                }
            i = j
            continue
        i += 1
    return theorems


def split_binders_and_type(signature: str, short_name: str) -> tuple[str, str]:
    """Split a Lean theorem signature into `(binders, return_type)` at the top-level `:`."""
    pos = signature.find(short_name)
    after = signature[pos + len(short_name):] if pos != -1 else signature
    depth = 0
    for idx, ch in enumerate(after):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            return after[:idx].strip(), after[idx + 1:].strip()
    return after.strip(), ""


def has_top_level_arrow(ret_type: str) -> bool:
    """Return True if `ret_type` contains an unparenthesized `→` or `->` (implication)."""
    depth = 0
    n = len(ret_type)
    for idx, ch in enumerate(ret_type):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "→":
                return True
            if ch == "-" and idx + 1 < n and ret_type[idx + 1] == ">":
                return True
    return False


def _strip_outer_parens(expr: str) -> str:
    """Remove redundant balanced outer parentheses around `expr`."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        wraps = True
        for idx, ch in enumerate(s):
            if ch in "([{⦃":
                depth += 1
            elif ch in ")]}⦄":
                depth -= 1
                if depth == 0 and idx != len(s) - 1:
                    wraps = False
                    break
        if wraps and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _top_level_text(expr: str) -> str:
    """Keep only characters at delimiter depth 0 (replacing nested spans with spaces)."""
    depth = 0
    out: list[str] = []
    for ch in expr:
        if ch in "([{⦃":
            depth += 1
            out.append(" ")
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
            out.append(" ")
        elif depth == 0:
            out.append(ch)
    return "".join(out)


def relation_matches_type(rel: str, ret_type: str) -> bool:
    """Check that `ret_type` syntactically expresses relation `rel` at top level."""
    s = _strip_outer_parens(ret_type)
    top = _top_level_text(s)
    is_negated = bool(re.match(r"^(?:¬|Not\b)", s))
    if rel == "subset":
        return not is_negated and ("⊆" in top or "HasSubset.Subset" in top)
    if rel == "ssubset":
        return not is_negated and ("⊂" in top or "SSubset" in top)
    if rel == "eq":
        return not is_negated and ("=" in top or "↔" in top)
    if rel == "not_subset":
        return is_negated and ("⊆" in s or "Subset" in s)
    return False


def _active_optional_theorems(all_theorems: dict[str, dict]) -> list[str]:
    """Return every optional theorem in `build.py` that is present in `all_theorems`."""
    cands: list[str] = [decl for decl, opt in ci.CO_CLOSED_THEOREMS.values() if opt]
    cands.extend(ci.OPTIONAL_CAPTURES.values())
    cands.extend(applied.split()[0] for _, _, _, applied in ci.OPTIONAL_EXTRA)
    return sorted({c for c in cands if c in all_theorems})


def audit_repository(repo: Path, git_rev: str | None = None) -> tuple[list[str], dict]:
    """Audit all Complexity Zoo theorems in `repo`, returning `(errors, report)`."""
    all_theorems: dict[str, dict] = {}
    for rel_path, src in iter_lean_sources(repo, git_rev):
        all_theorems.update(parse_public_theorems(rel_path, src))

    synth_index = {
        "declarations": {
            full: {
                "kind": "theorem",
                "docLink": "./" + info["file"].removesuffix(".lean") + f".html#{full}",
            }
            for full, info in all_theorems.items()
        }
    }
    usable = ci.load_theorems(synth_index)
    errors: list[str] = []

    # 1. Audit all required full-name references AND all active optional references.
    for ref in ci.full_name_references():
        if ref not in all_theorems:
            errors.append(f"missing required Zoo theorem: {ref}")
            continue
        info = all_theorems[ref]
        if BYPASS_RE.search(info["body"]):
            errors.append(f"kernel bypass (`sorry`/`admit`/`native_decide`) in {ref} ({info['file']}:{info['line']})")

    for ref in _active_optional_theorems(all_theorems):
        info = all_theorems[ref]
        if BYPASS_RE.search(info["body"]):
            errors.append(f"kernel bypass (`sorry`/`admit`/`native_decide`) in optional Zoo theorem {ref} ({info['file']}:{info['line']})")

    # 2. Validate every grid's library facts & auto-scanned theorem signatures.
    grid_stats: dict[str, dict] = {}
    checked_theorems: set[str] = set()
    sep_re = re.compile(r"_(%s)_" % "|".join(re.escape(r) for r in ci.RELATIONS))

    for tab_id, title, grid, intro in ci.GRID_SPECS:
        try:
            facts = ci.library_facts(grid, usable)
        except ValueError as exc:
            errors.append(f"grid {tab_id}: {exc}")
            continue

        direct_names: set[str] = set()
        for a, rel, b, applied in facts:
            for tok in ci._decl_tokens(applied):
                if tok not in usable:
                    errors.append(f"grid {tab_id} ({a} {rel} {b}): unknown token `{tok}`")
                    continue
                full = usable[tok][0]
                checked_theorems.add(full)
                direct_names.add(full)
                info = all_theorems.get(full)
                if not info:
                    errors.append(f"grid {tab_id}: `{full}` missing from parsed sources")
                    continue
                if BYPASS_RE.search(info["body"]):
                    errors.append(f"kernel bypass in {full} ({info['file']}:{info['line']})")
                # Strict unconditionality + relation-symbol check on auto-scanned A_<rel>_B theorems.
                short = full.rsplit(".", 1)[-1]
                if tok == short and sep_re.search(short, 1) and applied == short:
                    binders, ret_type = split_binders_and_type(info["signature"], short)
                    bad_params = conditional_binders(binders)
                    if bad_params:
                        errors.append(
                            f"conditional binder(s) {bad_params} on auto-scanned Zoo theorem "
                            f"{full} ({info['file']}:{info['line']})"
                        )
                    if info.get("scope_variables"):
                        errors.append(
                            f"enclosing conditional variable(s) {info['scope_variables']} in scope for "
                            f"auto-scanned Zoo theorem {full} ({info['file']}:{info['line']})"
                        )
                    if has_top_level_arrow(ret_type):
                        errors.append(
                            f"top-level implication (`→`/`->`) on auto-scanned Zoo theorem "
                            f"{full} ({info['file']}:{info['line']})"
                        )
                    if not relation_matches_type(rel, ret_type):
                        errors.append(
                            f"return type `{ret_type}` does not match relation `{rel}` on "
                            f"{full} ({info['file']}:{info['line']})"
                        )

        problems: list[str] = []
        _, tab_data = ci.build_grid(tab_id, title, grid, intro, usable,
                                    ci.load_exact_links(synth_index), problems)
        errors.extend(f"grid {tab_id}: {p}" for p in problems)
        counts = tab_data["counts"]
        proved_total = (counts["proved"] + counts["eq"] + counts["chained"]
                        + counts["refuted"] + counts["refuted_chained"])
        decided_total = proved_total + counts["known"] + counts["false"]
        grid_stats[tab_id] = {
            "classes": len(grid),
            "direct_theorems": len(direct_names),
            "proved_pairs": proved_total,
            "decided_pairs": decided_total,
            "open_targets": counts["known"] + counts["false"],
            "open_literature": counts["open"],
        }

    verified_co = sorted(
        cls for cls, (decl, _) in ci.CO_CLOSED_THEOREMS.items() if decl in usable
    )
    report = {
        "total_source_theorems": len(all_theorems),
        "zoo_theorems_audited": len(checked_theorems),
        "verified_co_closed": len(verified_co),
        "total_co_closed": len(ci.CO_CLOSED),
        "grids": grid_stats,
        "errors": errors,
    }
    return errors, report


def emit_lean_verifier(repo: Path, out_path: Path, git_rev: str | None = None) -> int:
    """Emit a Lean 4 file importing every active Zoo theorem's module and running `#print axioms`."""
    all_theorems: dict[str, dict] = {}
    for rel_path, src in iter_lean_sources(repo, git_rev):
        all_theorems.update(parse_public_theorems(rel_path, src))
    synth_index = {
        "declarations": {
            full: {
                "kind": "theorem",
                "docLink": "./" + info["file"].removesuffix(".lean") + f".html#{full}",
            }
            for full, info in all_theorems.items()
        }
    }
    usable = ci.load_theorems(synth_index)
    decls: set[str] = set(ci.full_name_references()) | set(_active_optional_theorems(all_theorems))
    for _, _, grid, _ in ci.GRID_SPECS:
        for _, _, _, applied in ci.library_facts(grid, usable):
            for tok in ci._decl_tokens(applied):
                if tok in usable:
                    decls.add(usable[tok][0])
    emitted = sorted(d for d in decls if d in all_theorems)
    modules = sorted({
        all_theorems[d]["file"].removesuffix(".lean").replace("/", ".")
        for d in emitted
    })
    lines = [
        *[f"import {m}" for m in modules],
        "",
        "/-! Auto-generated Complexity Zoo kernel-axiom verifier (`tools/class_inclusions/verify_edges.py`). -/",
        "",
        *[f"#print axioms {d}" for d in emitted],
        "",
    ]
    out_path.write_text("\n".join(lines), encoding="utf-8")
    return len(emitted)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", type=Path, default=HERE.parents[1],
                    help="path to cslib-frontier repository")
    ap.add_argument("--git-rev", default=None,
                    help="read CslibFrontier/ from a git revision instead of the working tree")
    ap.add_argument("--json-report", action="store_true",
                    help="print JSON coverage and audit summary to stdout")
    ap.add_argument("--emit-lean", type=Path, default=None,
                    help="write a Lean 4 `#print axioms` verifier script to this path")
    args = ap.parse_args(argv)
    errors, report = audit_repository(args.repo, git_rev=args.git_rev)
    if args.emit_lean is not None:
        n_decls = emit_lean_verifier(args.repo, args.emit_lean, git_rev=args.git_rev)
        print(f"wrote {args.emit_lean} ({n_decls} Zoo theorems)", file=sys.stderr)
    if args.json_report:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"verify_edges: audited {report['zoo_theorems_audited']} Zoo theorems, "
            f"{report['verified_co_closed']}/{report['total_co_closed']} verified CO_CLOSED, "
            f"{len(errors)} error(s)"
        )
    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
